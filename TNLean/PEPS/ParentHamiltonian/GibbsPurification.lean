/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Injective.VirtualBondGroundSpace
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Sites.Placement.Basic
public import QICLean.Channel.Schmidt.MaximalOverlap
public import QICLean.Analysis.Exponential.TraceExponentialPerturbation
public import QICLean.Probability.Concentration.MatrixCumulantSubadditivity
public import QICLean.Entropy.Relative.LiebTraceExponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The Gibbs marginal of a filtered Bell product

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570),
p. 2, Eqs. (3) and (4). The global purification identity holds for every Hermitian
Hamiltonian. Only the factorization into local filters uses commutation.
-/

@[expose] public section

open Matrix ManyBody NormedSpace
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.Gibbs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Group all system registers first and all ancillas second. The paper's product
of unnormalized Bell pairs is the vectorization of the identity. -/
theorem bell_product {V : Type*} [Fintype V] (D : V → ℕ)
    (x y : Config (fun v ↦ Fin (D v))) :
    virtualBondProduct D (fun v ↦ (x v, y v)) =
      (1 : Matrix (Config (fun v ↦ Fin (D v))) _ ℂ).vec (x, y) := by
  classical
  change _ = (1 : Matrix _ _ ℂ) y x
  rw [Matrix.one_apply]
  by_cases h : y = x
  · subst y
    simp [virtualBondProduct, virtualBondBell]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right (Ne.symm hv))

/-- Apply a filter to the system half of the Bell product. The trace of this
rank-one operator is the squared norm before normalization. -/
def filteredOuter (A : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  let ψ := (A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (1 : Matrix n n ℂ).vec
  vecMulVec ψ (star ψ)

/-- The ancilla marginal of the unnormalized filtered pair is its system Gram matrix. -/
theorem marginal (A : Matrix n n ℂ) :
    partialTraceRight (filteredOuter A) = A * Aᴴ := by
  simp only [filteredOuter, kronecker_mulVec_vec, Matrix.one_mul,
    partialTraceRight_vecMulVec_eq]
  rfl

/-- The Gibbs density at inverse temperature `β`. -/
def density (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (exp ((-β) • H)).trace⁻¹ • exp ((-β) • H)

/-- No locality hypothesis enters the global half-exponential formula. -/
theorem thermal_marginal (β : ℝ) {H : Matrix n n ℂ} (h : H.IsHermitian) :
    partialTraceRight (filteredOuter (exp ((-β / 2) • H))) = exp ((-β) • H) := by
  rw [marginal, ← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial, h.eq,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]

/-- The partition function is exactly the trace of the joint operator. -/
theorem thermal_trace (β : ℝ) {H : Matrix n n ℂ} (h : H.IsHermitian) :
    (filteredOuter (exp ((-β / 2) • H))).trace = (exp ((-β) • H)).trace := by
  rw [← trace_partialTraceRight, thermal_marginal β h]

/-- Normalizing before tracing gives Eq. (4) with no factor of the dimension. -/
theorem normalized_marginal (β : ℝ) {H : Matrix n n ℂ} (h : H.IsHermitian) :
    let R := filteredOuter (exp ((-β / 2) • H))
    partialTraceRight (R.trace⁻¹ • R) = density β H := by
  dsimp only
  rw [partialTraceRight_smul, thermal_trace β h, thermal_marginal β h]
  rfl

/-- A scalar energy shift cancels in the normalized density. -/
theorem density_shift (β c : ℝ) (H : Matrix n n ℂ) :
    density β (H + c • 1) = density β H := by
  unfold density
  rw [smul_add, smul_smul, Matrix.exp_add_smul_one, trace_smul, Complex.real_smul,
    ← Complex.coe_smul (Real.exp _), smul_smul, _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), mul_one]

variable [Nonempty n]

theorem partition_positive (β : ℝ) {H : Matrix n n ℂ} (h : H.IsHermitian) :
    0 < (exp ((-β) • H)).trace :=
  (Matrix.IsHermitian.posDef_exp (h.smul (IsSelfAdjoint.all (-β)))).trace_pos

theorem density_posDef (β : ℝ) {H : Matrix n n ℂ} (h : H.IsHermitian) :
    (density β H).PosDef :=
  (Matrix.IsHermitian.posDef_exp (h.smul (IsSelfAdjoint.all (-β)))).smul
    (inv_pos.mpr (partition_positive β h))

theorem density_trace (β : ℝ) {H : Matrix n n ℂ} (h : H.IsHermitian) :
    (density β H).trace = 1 := by
  rw [density, trace_smul, smul_eq_mul, inv_mul_cancel₀ (partition_positive β h).ne']

variable {V I : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S : I → Finset V}
  (Φ : Interaction X S)

/-- Exponentiation of a local interaction term preserves its support. -/
theorem filter_mem (β : ℝ) (i : I) :
    exp ((-β / 2) • Φ.term i) ∈ supportedOperators X (S i) := by
  apply exp_mem_supportedOperators
  rw [← Complex.coe_smul]
  exact SMulMemClass.smul_mem _ (Φ.mem i)

theorem filter_posDef (β : ℝ) (h : ∀ i, (Φ.term i).IsHermitian) (i : I) :
    (exp ((-β / 2) • Φ.term i)).PosDef :=
  Matrix.IsHermitian.posDef_exp ((h i).smul (IsSelfAdjoint.all _))

/-- Change the energy origin of each interaction term separately. -/
def shifted (c : I → ℝ) : Interaction X S where
  term i := Φ.term i + c i • 1
  mem i := add_mem (Φ.mem i) (by
    rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ (one_mem _))

theorem shifted_hermitian (c : I → ℝ) (h : ∀ i, (Φ.term i).IsHermitian) (i : I) :
    ((shifted Φ c).term i).IsHermitian :=
  (h i).add (isHermitian_one.smul (IsSelfAdjoint.all (c i)))

theorem shifted_commute (c : I → ℝ) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
    (i j : I) : Commute ((shifted Φ c).term i) ((shifted Φ c).term j) :=
  ((hc i j).add_right ((Commute.one_right _).smul_right (c j))).add_left
    ((Commute.one_left _).smul_left (c i))

/-- For nonnegative inverse temperature, shifting each term by its operator
norm gives the contraction bound used before Eq. (3). -/
theorem shifted_filter_le_one {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ i, (Φ.term i).IsHermitian) (i : I) :
    exp ((-β / 2) • (shifted Φ (fun j ↦ ‖Φ.term j‖)).term i) ≤ 1 := by
  let A := (-β / 2) • Φ.term i
  have ha : A.IsHermitian := (h i).smul (IsSelfAdjoint.all _)
  have he : (-β / 2) * ‖Φ.term i‖ = -‖A‖ := by
    unfold A
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith : -β / 2 ≤ 0),
      neg_mul, neg_neg]
  change exp ((-β / 2) • (Φ.term i + ‖Φ.term i‖ • 1)) ≤ 1
  rw [smul_add, smul_smul, he, Matrix.exp_add_smul_one]
  have hb := (ha.exp_mem_Icc_of_norm_le (le_refl ‖A‖)).2
  refine (smul_le_smul_of_nonneg_left hb (Real.exp_pos (-‖A‖)).le).trans ?_
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

variable [Fintype I]

/-- The system filter of Eq. (3) as an order-independent product. -/
def localProduct (β : ℝ) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) :=
  Finset.univ.noncommProd (fun i ↦ exp ((-β / 2) • Φ.term i))
    fun i _ j _ _ ↦ (((hc i j).smul_left (-β / 2)).smul_right (-β / 2)).exp

theorem localProduct_eq (β : ℝ) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) :
    localProduct Φ β hc = exp ((-β / 2) • Φ.hamiltonian) := by
  rw [LocalInteraction.hamiltonian, Finset.smul_sum]
  exact (Matrix.exp_sum_of_commute Finset.univ (fun i ↦ (-β / 2) • Φ.term i)
    (fun i _ j _ _ ↦ ((hc i j).smul_left _).smul_right _)).symm

/-- The partition function also normalizes the state made with the local factors. -/
theorem commuting_trace (β : ℝ) (h : ∀ i, (Φ.term i).IsHermitian)
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) :
    (filteredOuter (localProduct Φ β hc)).trace = (exp ((-β) • Φ.hamiltonian)).trace := by
  rw [localProduct_eq]
  exact thermal_trace β (Interaction.isHermitian_hamiltonian h)

/-- Eq. (4) for the product of the local filters. -/
theorem commuting_marginal (β : ℝ) (h : ∀ i, (Φ.term i).IsHermitian)
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) :
    let R := filteredOuter (localProduct Φ β hc)
    partialTraceRight (R.trace⁻¹ • R) = density β Φ.hamiltonian := by
  rw [localProduct_eq]
  exact normalized_marginal β (Interaction.isHermitian_hamiltonian h)

/-- Independent scalar shifts of the local energies leave Eq. (4) unchanged. -/
theorem density_shift_terms (β : ℝ) (c : I → ℝ) :
    density β (shifted Φ c).hamiltonian = density β Φ.hamiltonian := by
  simp only [LocalInteraction.hamiltonian, shifted, Finset.sum_add_distrib, ← Finset.sum_smul,
    density_shift]

/-- The shifted local product prepares the original Gibbs density. -/
theorem shifted_commuting_marginal (β : ℝ) (c : I → ℝ)
    (h : ∀ i, (Φ.term i).IsHermitian) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) :
    let R := filteredOuter (localProduct (shifted Φ c) β (shifted_commute Φ c hc))
    partialTraceRight (R.trace⁻¹ • R) = density β Φ.hamiltonian :=
  (commuting_marginal _ β (shifted_hermitian Φ c h) (shifted_commute Φ c hc)).trans
    (density_shift_terms Φ β c)

end TNLean.PEPS.Gibbs
