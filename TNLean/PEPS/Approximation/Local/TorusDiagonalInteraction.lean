/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.Torus.TorusSiteTensor
public import QICLean.ManyBody.Hamiltonian.KroneckerSum
public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.ManyBody.Sites.RegionState
import QICLean.Analysis.Isometry.UnitaryMulVecInner

/-!
# One tensor for locally conjugated diagonal ground states on all square tori

A fixed finite pattern of offsets and a real function of the spins on that pattern
give a diagonal interaction. A nondegenerate ground configuration is fixed by
every translation, so it is constant. Its label can be chosen *before* the side
length: on constant configurations all energies have the same volume factor.

A uniform on-site change of basis followed by diagonal gates on horizontal and
vertical bonds can entangle this state. The resulting Hamiltonian still has an
exact ground-state PEPS with one repeated tensor of bond dimension equal to the
physical dimension. This is a special case of the local question in Cirac,
Garre-Rubio and Pérez-García, arXiv:1903.09439, §2.2, Question 9.
-/

@[expose] public section

open Matrix ManyBody
open scoped BigOperators

namespace TNLean.PEPS

namespace TorusDiagonalInteraction

variable {k q L : ℕ} [NeZero L]

/-- Sum of all torus translates of a diagonal interaction on a fixed pattern of integer offsets. -/
def energy (offset : Fin k → ℤ × ℤ) (h : (Fin k → Fin q) → ℝ)
    (σ : TorusVertex L L → Fin q) : ℝ :=
  ∑ v : TorusVertex L L, h fun i ↦
    σ (v + ((↑(offset i).1 : ZMod L), (↑(offset i).2 : ZMod L)))

/-- Translating the configuration permutes the summands in its energy. -/
theorem energy_translate (offset : Fin k → ℤ × ℤ) (h : (Fin k → Fin q) → ℝ)
    (σ : TorusVertex L L → Fin q) (t : TorusVertex L L) :
    energy offset h (fun v ↦ σ (t + v)) = energy offset h σ := by
  unfold energy
  apply Fintype.sum_equiv (Equiv.addLeft t)
  intro v
  simp [add_assoc]

/-- Constant configurations have a common volume factor in their energies. -/
theorem energy_const (offset : Fin k → ℤ × ℤ) (h : (Fin k → Fin q) → ℝ) (a : Fin q) :
    energy (L := L) offset h (fun _ ↦ a) =
      (Fintype.card (TorusVertex L L) : ℝ) * h (fun _ ↦ a) := by
  simp [energy, nsmul_eq_mul]

private theorem single_mem_groundSpace {n : Type*} [Fintype n] [DecidableEq n]
    (e : n → ℝ) (E : ℝ) (i : n) (hi : e i = E) :
    EuclideanSpace.single i (1 : ℂ) ∈ groundSpace (diagonal fun k ↦ (e k : ℂ)) E := by
  rw [mem_groundSpace_diagonal_iff]
  intro j hj
  have hji : i ≠ j := by rintro rfl; exact hj (by rw [hi])
  simp [Ne.symm hji]

private theorem groundSpace_eq_basisLine {n : Type*} [Fintype n] [DecidableEq n]
    (e : n → ℝ) (E : ℝ) (i : n) (hi : e i = E)
    (hdim : Module.finrank ℂ (groundSpace (diagonal fun k ↦ (e k : ℂ)) E) = 1) :
    groundSpace (diagonal fun k ↦ (e k : ℂ)) E = ℂ ∙ EuclideanSpace.single i 1 := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (single_mem_groundSpace e E i hi)
  · rw [hdim, finrank_span_singleton]
    simp

private theorem unique_groundLabel {n : Type*} [Fintype n] [DecidableEq n]
    (e : n → ℝ) (E : ℝ) {i j : n} (hi : e i = E) (hj : e j = E)
    (hdim : Module.finrank ℂ (groundSpace (diagonal fun k ↦ (e k : ℂ)) E) = 1) :
    j = i := by
  have hmem := single_mem_groundSpace e E j hj
  rw [groundSpace_eq_basisLine e E i hi hdim, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  by_contra hne
  have := congrArg (fun ψ : EuclideanSpace ℂ n ↦ ψ j) hc
  simp [hne] at this

/-- A label minimizing the interaction on constant inputs gives the unique ground configuration
on *every* torus where the ground energy is simple and separated from higher energies. -/
theorem groundSpace_eq_const {offset : Fin k → ℤ × ℤ} {h : (Fin k → Fin q) → ℝ}
    {a : Fin q} (ha : ∀ b, h (fun _ ↦ a) ≤ h (fun _ ↦ b)) {E Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : IsGapped (diagonal fun σ ↦ (energy (L := L) offset h σ : ℂ)) E Δ)
    (hdim : Module.finrank ℂ (groundSpace
      (diagonal fun σ ↦ (energy (L := L) offset h σ : ℂ)) E) = 1) :
    groundSpace (diagonal fun σ ↦ (energy (L := L) offset h σ : ℂ)) E =
      ℂ ∙ EuclideanSpace.single (fun _ ↦ a) 1 := by
  obtain ⟨⟨σ, hσ⟩, hlower⟩ := (isGapped_diagonal_iff _).mp hgap
  have hconst : σ = fun _ ↦ σ 0 := by
    funext t
    have heq := unique_groundLabel _ E hσ ((energy_translate offset h σ t).trans hσ) hdim
    simpa using congrFun heq 0
  have hle : energy (L := L) offset h (fun _ ↦ a) ≤ E := by
    rw [← hσ, hconst, energy_const, energy_const]
    exact mul_le_mul_of_nonneg_left (ha _) (by positivity)
  apply groundSpace_eq_basisLine _ E _ _ hdim
  rcases hlower (fun _ ↦ a) with heq | hgt
  · exact heq
  · linarith

/-- A site tensor applying horizontal and vertical pair weights to a product vector.
The top and right legs carry the physical spin to its two neighbours. -/
def pairSiteTensor (u : Fin q → ℂ) (x y : Fin q → Fin q → ℂ)
    (t r b l s : Fin q) : ℂ :=
  if t = s ∧ r = s then u s * (x s l * y s b) else 0

/-- Only the horizontal and vertical bond assignments equal to the physical configuration
survive. Thus the contraction multiplies each pair weight exactly once. -/
theorem stateCoeff_pairSiteTensor [Fact (1 < L)] [Fact (2 < L)]
    (u : Fin q → ℂ) (x y : Fin q → Fin q → ℂ) (σ : TorusVertex L L → Fin q) :
    stateCoeff (torusSiteTensor (pairSiteTensor u x y)) σ =
      ∏ v, u (σ v) * (x (σ v) (σ (v.1 - 1, v.2)) * y (σ v) (σ (v.1, v.2 - 1))) := by
  rw [stateCoeff_torusSiteTensor, Fintype.sum_eq_single σ, Fintype.sum_eq_single σ]
  · simp [pairSiteTensor]
  · intro vb hvb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hvb
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun H ↦ hv H.1)
  · intro hb hhb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hhb
    exact Finset.sum_eq_zero fun vb _ ↦
      Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun H ↦ hv H.2)

/-- Apply a uniform on-site matrix, then diagonal gates on every horizontal and vertical bond. -/
def circuit (U : Matrix (Fin q) (Fin q) ℂ) (x y : Fin q → Fin q → ℂ) :
    Matrix (TorusVertex L L → Fin q) (TorusVertex L L → Fin q) ℂ :=
  diagonal (fun σ ↦ ∏ v, x (σ v) (σ (v.1 - 1, v.2)) * y (σ v) (σ (v.1, v.2 - 1))) *
    piKronecker (fun _ ↦ U)

/-- Unitary on-site matrices and unit-modulus pair weights give a unitary on the torus. -/
theorem circuit_mem_unitaryGroup {U : Matrix (Fin q) (Fin q) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) {x y : Fin q → Fin q → ℂ}
    (hx : ∀ i j, ‖x i j‖ = 1) (hy : ∀ i j, ‖y i j‖ = 1) :
    circuit (L := L) U x y ∈ unitaryGroup _ ℂ := by
  refine mul_mem ?_ (piKronecker_mem_unitaryGroup fun _ ↦ hU)
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext σ
  change _ * (starRingEnd ℂ) _ = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_prod]
  simp [hx, hy]

/-- A column of the circuit indexed by a uniform configuration is the repeated tensor state. -/
theorem circuit_single_eq_peps [Fact (1 < L)] [Fact (2 < L)] (U : Matrix (Fin q) (Fin q) ℂ)
    (x y : Fin q → Fin q → ℂ) (a : Fin q) :
    toEuclideanLin (circuit (L := L) U x y) (EuclideanSpace.single (fun _ ↦ a) 1) =
      WithLp.toLp 2 (stateCoeff (torusSiteTensor (pairSiteTensor (fun i ↦ U i a) x y))) := by
  ext σ
  change (circuit U x y *ᵥ Pi.single _ 1) σ =
    stateCoeff (torusSiteTensor (pairSiteTensor (fun i ↦ U i a) x y)) σ
  rw [mulVec_single_one, col_apply, circuit, diagonal_mul, piKronecker_apply,
    stateCoeff_pairSiteTensor]
  simp only [Finset.prod_mul_distrib]
  exact mul_comm _ _

private theorem regionState_eq_of_groundLine {V : Type*} [Fintype V] [DecidableEq V]
    {ψ Ω : EuclideanSpace ℂ (V → Fin q)} (hψ : ‖ψ‖ = 1) (hΩ : ‖Ω‖ = 1)
    (hmem : Ω ∈ ℂ ∙ ψ) (R : Finset V) : regionState Ω R = regionState ψ R := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have hc : ‖c‖ = 1 := by simpa [norm_smul, hψ] using hΩ
  unfold regionState
  congr 1
  ext i j
  simp only [vecMulVec_apply, Pi.star_apply, PiLp.smul_apply, smul_eq_mul,
    star_mul', Complex.star_def]
  calc
    _ = (c * (starRingEnd ℂ) c) * (ψ i * (starRingEnd ℂ) (ψ j)) := by ring
    _ = _ := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]

/-- In any unitarily conjugated model the column indexed by the minimizing constant
configuration is a unit ground vector. All unit ground vectors have its regional states. -/
theorem groundColumn_unitaryConj {offset : Fin k → ℤ × ℤ} {h : (Fin k → Fin q) → ℝ}
    {a : Fin q} (ha : ∀ b, h (fun _ ↦ a) ≤ h (fun _ ↦ b))
    {W : Matrix (TorusVertex L L → Fin q) (TorusVertex L L → Fin q) ℂ}
    (hW : W ∈ unitaryGroup _ ℂ) {E Δ : ℝ} (hΔ : 0 < Δ) :
    let H := diagonal fun σ ↦ (energy (L := L) offset h σ : ℂ)
    IsGapped (W * H * Wᴴ) E Δ → Module.finrank ℂ (groundSpace (W * H * Wᴴ) E) = 1 →
      let ψ := toEuclideanLin W (EuclideanSpace.single (fun _ ↦ a) 1)
      ‖ψ‖ = 1 ∧ groundSpace (W * H * Wᴴ) E = ℂ ∙ ψ ∧
        ∀ Ω ∈ groundSpace (W * H * Wᴴ) E, ‖Ω‖ = 1 → ∀ R, regionState Ω R = regionState ψ R := by
  intro H hgap hdim ψ
  have hinj : Function.Injective (toEuclideanLin W) := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ norm_eq_zero.mp ?_
    have hn := Matrix.norm_eq_of_mulVec_eq hW (x := z) (x' := toEuclideanLin W z) rfl
    simpa [hz] using hn.symm
  rw [groundSpace_unitary_conj hW] at hdim
  have hdim' := (Submodule.equivMapOfInjective (toEuclideanLin W) hinj
    (groundSpace H E)).finrank_eq.trans hdim
  have hline := groundSpace_eq_const ha hΔ
    ((isGapped_unitary_conj_iff hW).mp hgap) hdim'
  have hspan : groundSpace (W * H * Wᴴ) E = ℂ ∙ ψ :=
    groundSpace_unitary_conj_eq_span hW hline
  have hunit : ‖ψ‖ = 1 :=
    (Matrix.norm_eq_of_mulVec_eq hW (x := EuclideanSpace.single (fun _ ↦ a) 1)
      rfl).trans (by simp)
  exact ⟨hunit, hspan, fun Ω hΩ hnorm R ↦
    regionState_eq_of_groundLine hunit hnorm (hspan ▸ hΩ) R⟩

/-- For a fixed diagonal interaction conjugated by the specified local circuit, choose one
bond-`q` tensor before the torus side. On every simple gapped volume its unit vector spans the
whole ground space, hence reproduces every reduced density matrix exactly. -/
theorem exists_uniform_groundTensor [NeZero q] (offset : Fin k → ℤ × ℤ)
    (h : (Fin k → Fin q) → ℝ) {U : Matrix (Fin q) (Fin q) ℂ} (hU : U ∈ unitaryGroup _ ℂ)
    {x y : Fin q → Fin q → ℂ} (hx : ∀ i j, ‖x i j‖ = 1) (hy : ∀ i j, ‖y i j‖ = 1) :
    ∃ A : Fin q → Fin q → Fin q → Fin q → Fin q → ℂ,
      ∀ (N : ℕ) [NeZero N] [Fact (1 < N)] [Fact (2 < N)] (E Δ : ℝ), 0 < Δ →
        let H := diagonal fun σ ↦ (energy (L := N) offset h σ : ℂ)
        let W := circuit (L := N) U x y
        IsGapped (W * H * Wᴴ) E Δ → Module.finrank ℂ (groundSpace (W * H * Wᴴ) E) = 1 →
          let ψ := WithLp.toLp 2 (stateCoeff (torusSiteTensor (width := N) (height := N) A))
          ‖ψ‖ = 1 ∧ groundSpace (W * H * Wᴴ) E = ℂ ∙ ψ ∧
            ∀ Ω ∈ groundSpace (W * H * Wᴴ) E, ‖Ω‖ = 1 →
              ∀ R, regionState Ω R = regionState ψ R := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ
    (fun b : Fin q ↦ h (fun _ ↦ b)) Finset.univ_nonempty
  refine ⟨pairSiteTensor (fun i ↦ U i a) x y, ?_⟩
  intro N _ _ _ E Δ hΔ H W hgap hdim ψ
  have hW := circuit_mem_unitaryGroup (L := N) hU hx hy
  have result := groundColumn_unitaryConj (fun b ↦ ha b (Finset.mem_univ b)) hW hΔ hgap hdim
  simpa only [circuit_single_eq_peps, W] using result

end TorusDiagonalInteraction

end TNLean.PEPS
