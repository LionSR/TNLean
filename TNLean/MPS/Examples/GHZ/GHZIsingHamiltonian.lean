/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.GHZ.GHZParentHamiltonian
public import TNLean.MPS.Examples.Spin.SpinOperator
public import TNLean.MPS.Examples.GHZ.GHZ
public import QICLean.Algebra.SpinCover.Basic
import QICLean.Algebra.Combinatorics.TupleEquiv
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.ShiftedParentHamiltonian
import TNLean.Algebra.CyclicSuccessor
import QICLean.ManyBody.Hamiltonian.KroneckerSum

/-!
# GHZ state: the ferromagnetic Ising parent Hamiltonian and spectral gap

**Source.** Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127),
`Papers/2011.12127/TN-Review-main.tex` lines 1194--1196 and line 2205: the
ferromagnetic Ising Hamiltonian \(H_{\mathrm{Ising}} = -\sum_i Z_i Z_{i+1}\) is
a parent Hamiltonian of the GHZ state with a twofold-degenerate ground space
spanned by \(\ket{0}^{\otimes N}\) and \(\ket{1}^{\otimes N}\). The two-site
local support \(\mathcal G_2 = \operatorname{span}\{\ket{00}, \ket{11}\}\) and
the local interaction \(\tfrac12 I - (\ketbra{00}{00} + \ketbra{11}{11})\) (up
to an additive constant) appear in Fernández-González, Wolf, Sanz,
Pérez-García 2012 (arXiv:1210.6613), `Papers/1210.6613/UncleHMPS.tex`
lines 432--455.

**Formalized here.**
* On two qubits, \(Z \otimes Z\) is a self-adjoint involution whose \(+1\)
  eigenspace is the two-site local ground space \(\mathcal G_2(A_{\mathrm{GHZ}})\).
* Consequently, the canonical two-site parent interaction is
  \(\tfrac12(I - Z \otimes Z) = \tfrac12(h_{\mathrm{Ising}} + I)
  = I - \ketbra{00}{00} - \ketbra{11}{11}\), where
  \(h_{\mathrm{Ising}} = -(Z \otimes Z)\).
* On a periodic ring of \(N \ge 2\) qubits, the translation-invariant Ising
  Hamiltonian \(H_{\mathrm{Ising}, N} = -\sum_i Z_i Z_{i+1}\) satisfies
  \(H_{\mathrm{Ising}, N} + N I = 2 H^{(2)}_{\mathrm{parent}}\).
* Its exact ground energy is \(-N\), its ground space
  \(\ker(H_{\mathrm{Ising}, N} + N I)\) is the two-dimensional span of
  \(\ket{0}^{\otimes N}\) and \(\ket{1}^{\otimes N}\), and its exact periodic
  spectral gap is \(4\): every nonconstant periodic bitstring carries an even
  positive number of domain walls (hence at least two, costing energy at least
  \(4\)), and a single spin flip attains energy \(-N + 4\).

## Main definitions
* `MPSTensor.isingZZ` : the two-site operator \(Z \otimes Z\)
* `MPSTensor.isingTwoSite` : the two-site ferromagnetic Ising interaction
  \(-(Z \otimes Z)\)
* `MPSTensor.isingRingInteraction` : the translation-invariant Ising
  interaction on a ring of \(N\) qubits
* `MPSTensor.isingHamiltonian` : the periodic ferromagnetic Ising Hamiltonian
  \(H_{\mathrm{Ising}, N} = -\sum_i Z_i Z_{i+1}\)

## Main results
* `MPSTensor.isingZZ_comp_self`, `MPSTensor.isingZZ_toMatrix'_isHermitian` :
  \(Z \otimes Z\) is a self-adjoint involution
* `MPSTensor.ghz_groundSpace_two_eq_eigenspace` :
  \(\mathcal G_2(A_{\mathrm{GHZ}}) = \{v : (Z \otimes Z) v = v\}\)
* `MPSTensor.ghz_parentInteraction_two_eq`,
  `MPSTensor.isingTwoSite_shift_eq_parentInteraction` :
  \(h_{\mathrm{GHZ}} = \tfrac12(I - Z \otimes Z) = \tfrac12(h_{\mathrm{Ising}} + I)\)
* `MPSTensor.isingHamiltonian_add_eq_parentHamiltonian` :
  \(H_{\mathrm{Ising}, N} + N I = 2 H^{(2)}_{\mathrm{parent}}\)
* `MPSTensor.isingHamiltonian_eigenvalue_ge`,
  `MPSTensor.isingHamiltonian_hasEigenvalue_ground`,
  `MPSTensor.isingHamiltonian_groundSpace_eq`,
  `MPSTensor.isingHamiltonian_groundSpace_finrank` :
  exact ground energy \(-N\) and two-dimensional ground space
* `MPSTensor.isingHamiltonian_isGapped`,
  `MPSTensor.isingHamiltonian_hasEigenvalue_firstExcited`,
  `MPSTensor.isingHamiltonian_isGapped_iff` :
  exact periodic spectral gap \(4\)
* `MPSTensor.isingHamiltonian_add_field_unstable` : an arbitrarily weak field
  \(\varepsilon\sum_i Z_i\) splits the two ground states by \(2\varepsilon N\); the gap is
  exactly \(\min(2\varepsilon N, 4 + 2\varepsilon)\)
* `MPSTensor.eventually_not_exists_isingHamiltonian_add_field_patch` : the conclusion of the
  stability theorem fails for every \(\varepsilon > 0\)

## References
* [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- Cirac, Pérez-García,
  Schuch, Verstraete, *Matrix product states and projected entangled pair
  states: Concepts, symmetries, theorems*, lines 1194--1196 and line 2205.
* [arXiv:1210.6613](https://arxiv.org/abs/1210.6613) -- Fernández-González,
  Wolf, Sanz, Pérez-García, *Frustration free gapless Hamiltonians for matrix
  product states*, Section 3, lines 432--455.
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace ComplexConjugate ComplexOrder
open Matrix Finset

noncomputable section

namespace MPSTensor

/-! ### The two-site ferromagnetic Ising interaction -/

/-- The two-site operator \(Z \otimes Z = \sigma^z_0 \sigma^z_1\) acting on
two-qubit coefficient vectors. -/
def isingZZ : NSiteSpace (Fin 2) 2 →ₗ[ℂ] NSiteSpace (Fin 2) 2 :=
  siteOperator (SpinCover.pauli 2) 0 ∘ₗ siteOperator (SpinCover.pauli 2) 1

/-- The coordinate formula for \(Z \otimes Z\): it multiplies the amplitude of
\(\ket{s_0 s_1}\) by \((-1)^{s_0 + s_1}\). -/
@[simp] lemma isingZZ_apply (v : NSiteSpace (Fin 2) 2) (s : Fin 2 → Fin 2) :
    isingZZ v s = (-1 : ℂ) ^ ((s 0).val + (s 1).val) * v s := by
  have hs : s = ![s 0, s 1] := Matrix.eq_vecCons_fin_two s
  conv_lhs => rw [hs]
  conv_rhs => rw [hs]
  generalize s 0 = a
  generalize s 1 = b
  simp only [isingZZ, LinearMap.comp_apply, siteOperator_apply, Fin.sum_univ_two]
  have hup0 : ∀ x y : Fin 2, Function.update ![a, b] 0 x = ![x, b] := fun x y => by
    ext k; fin_cases k <;> rfl
  have hup1 : ∀ x y : Fin 2, Function.update ![x, b] 1 y = ![x, y] := fun x y => by
    ext k; fin_cases k <;> rfl
  simp only [hup0 _ b, hup1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  fin_cases a <;> fin_cases b <;>
    simp [SpinCover.pauli_two]

/-- The two-site ferromagnetic Ising interaction \(-(Z \otimes Z)\) of
arXiv:2011.12127, lines 1194--1196. -/
def isingTwoSite : NSiteSpace (Fin 2) 2 →ₗ[ℂ] NSiteSpace (Fin 2) 2 :=
  -isingZZ

@[simp] lemma isingTwoSite_apply (v : NSiteSpace (Fin 2) 2) (s : Fin 2 → Fin 2) :
    isingTwoSite v s = -((-1 : ℂ) ^ ((s 0).val + (s 1).val) * v s) := by
  rw [isingTwoSite, LinearMap.neg_apply, Pi.neg_apply, isingZZ_apply]

/-- The two-site operator \(Z \otimes Z\) is an involution: \((Z \otimes Z)^2 = I\). -/
theorem isingZZ_comp_self : isingZZ ∘ₗ isingZZ = LinearMap.id := by
  ext v s
  simp only [LinearMap.comp_apply, LinearMap.id_apply, isingZZ_apply, ← mul_assoc, ← pow_add]
  have heven : Even (((s 0).val + (s 1).val) + ((s 0).val + (s 1).val)) :=
    ⟨(s 0).val + (s 1).val, by ring⟩
  rw [heven.neg_one_pow, one_mul]

/-- The matrix of \(Z \otimes Z\) in the computational basis is diagonal with
entries \((-1)^{s_0 + s_1}\). -/
private lemma isingZZ_toMatrix'_eq_diagonal :
    LinearMap.toMatrix' isingZZ =
      Matrix.diagonal (fun s : Fin 2 → Fin 2 => (-1 : ℂ) ^ ((s 0).val + (s 1).val)) := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => funext fun s => ?_
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix',
    Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, isingZZ_apply]

/-- The two-site operator \(Z \otimes Z\) is self-adjoint (Hermitian in the
computational basis). -/
theorem isingZZ_toMatrix'_isHermitian : (LinearMap.toMatrix' isingZZ).IsHermitian := by
  rw [isingZZ_toMatrix'_eq_diagonal, Matrix.isHermitian_diagonal_iff]
  intro s
  simp [IsSelfAdjoint]

private lemma twoSiteKet_apply_vec (a b c d : Fin 2) :
    twoSiteKet a b ![c, d] = if c = a ∧ d = b then 1 else 0 := by
  have heq : (![c, d] = fun k : Fin 2 => if k = 0 then a else b) ↔ (c = a ∧ d = b) := by
    constructor
    · intro h
      exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩
      ext k; fin_cases k <;> rfl
  simp [twoSiteKet, Pi.single_apply, heq]

/-- The two-site local ground space of the GHZ tensor is the \(+1\) eigenspace
of \(Z \otimes Z\). Source: arXiv:1210.6613, lines 449--455, and
arXiv:2011.12127, lines 1194--1196. -/
theorem ghz_groundSpace_two_eq_eigenspace :
    groundSpace ghzTensor 2 = Module.End.eigenspace isingZZ 1 := by
  ext v
  rw [mem_ghz_groundSpace_two_iff, Module.End.mem_eigenspace_iff, one_smul, funext_iff]
  refine forall_congr' fun s => ?_
  rw [isingZZ_apply]
  generalize s 0 = a
  generalize s 1 = b
  fin_cases a <;> fin_cases b <;> simp [neg_eq_self]

/-- The two-site parent interaction of `ghzTensor` is \(\tfrac12(I - Z \otimes Z)\),
the orthogonal projector onto the \(-1\) eigenspace of \(Z \otimes Z\).
Source: arXiv:2011.12127, lines 1194--1196 and line 2205; arXiv:1210.6613,
lines 449--455. -/
theorem ghz_parentInteraction_two_eq :
    parentInteraction ghzTensor 2 = (1 / 2 : ℂ) • (LinearMap.id - isingZZ) :=
  parentInteraction_eq_of_isHermitian_involution isingZZ_toMatrix'_isHermitian isingZZ_comp_self
    ghz_groundSpace_two_eq_eigenspace

/-- Bridge: shifting the two-site Ising interaction \(-(Z \otimes Z)\) by the
identity and halving gives the canonical two-site GHZ parent interaction:
\(\tfrac12(h_{\mathrm{Ising}} + I) = h_{\mathrm{GHZ}}\). -/
theorem isingTwoSite_shift_eq_parentInteraction :
    (1 / 2 : ℂ) • (isingTwoSite + LinearMap.id) = parentInteraction ghzTensor 2 := by
  rw [ghz_parentInteraction_two_eq, isingTwoSite, neg_add_eq_sub]

/-- Coordinate form of the two-site GHZ parent interaction matching
arXiv:1210.6613, lines 449--455:
\(h_{\mathrm{GHZ}} = I - \ketbra{00}{00} - \ketbra{11}{11}\). -/
theorem ghz_parentInteraction_two_eq_sub_kets (v : NSiteSpace (Fin 2) 2) :
    parentInteraction ghzTensor 2 v =
      v - (v ![0, 0] • twoSiteKet 0 0 + v ![1, 1] • twoSiteKet 1 1) := by
  rw [ghz_parentInteraction_two_eq]
  ext s
  rw [Matrix.eq_vecCons_fin_two s]
  generalize s 0 = a
  generalize s 1 = b
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, isingZZ_apply,
    Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, twoSiteKet_apply_vec]
  fin_cases a <;> fin_cases b <;> norm_num <;> ring

/-! ### The periodic ferromagnetic Ising Hamiltonian -/

/-- The translation-invariant nearest-neighbour ferromagnetic Ising interaction
on a periodic ring of \(N\) qubits, placing \(-(Z \otimes Z)\) on each cyclic
bond \((i, i + 1)\) when \(N \ge 2\) (and zero on the degenerate \(N = 1\) ring,
where the two-site window exceeds the ring length). -/
noncomputable abbrev isingRingInteraction (N : ℕ) [NeZero N] :=
  ManyBody.Interaction.translationInvariant (α := Fin 2) N
    (LinearMap.toMatrix' isingTwoSite)

/-- Source: arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`
lines 1194--1196 and line 2205. For \(N \ge 2\), the periodic ferromagnetic
Ising Hamiltonian \(H_{\mathrm{Ising}, N} = -\sum_{i=0}^{N-1} Z_i Z_{i+1}\)
on a ring of \(N\) qubits; for \(N = 1\), the underlying translation-invariant
interaction zeroes two-site windows exceeding the ring length, so
`isingHamiltonian 1 = 0`. -/
def isingHamiltonian (N : ℕ) [NeZero N] : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (isingRingInteraction N).hamiltonian

/-- The periodic ferromagnetic Ising Hamiltonian is Hermitian. -/
theorem isingHamiltonian_isHermitian {N : ℕ} [NeZero N] :
    (isingHamiltonian N).IsHermitian := by
  refine ManyBody.Interaction.isHermitian_hamiltonian fun i =>
    ManyBody.Interaction.isHermitian_translationInvariant_term ?_ i
  rw [isingTwoSite, map_neg]
  exact isingZZ_toMatrix'_isHermitian.neg

/-- The matrix of the two-site Ising interaction is diagonal with entries
\(-(-1)^{s_0 + s_1}\). -/
private lemma isingTwoSite_toMatrix'_eq_diagonal :
    LinearMap.toMatrix' isingTwoSite =
      Matrix.diagonal (fun s : Fin 2 → Fin 2 => -((-1 : ℂ) ^ ((s 0).val + (s 1).val))) := by
  rw [isingTwoSite, map_neg, isingZZ_toMatrix'_eq_diagonal, ← Matrix.diagonal_neg]

/-- On a ring of \(N \ge 2\) qubits, the periodic ferromagnetic Ising
Hamiltonian is diagonal in the computational basis with diagonal entry
\(-\sum_{i} (-1)^{\sigma_i + \sigma_{i+1}}\) at configuration \(\sigma\). -/
theorem isingHamiltonian_eq_diagonal {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    isingHamiltonian N =
      Matrix.diagonal (fun σ : Fin N → Fin 2 =>
        -∑ i : Fin N, (-1 : ℂ) ^ ((σ i).val + (σ (i + 1)).val)) := by
  have hterm (i : Fin N) :
      (isingRingInteraction N).term i =
        Matrix.diagonal (fun σ : Fin N → Fin 2 =>
          -((-1 : ℂ) ^ ((σ i).val + (σ (i + 1)).val))) := by
    rw [isingRingInteraction, isingTwoSite_toMatrix'_eq_diagonal,
      ManyBody.Interaction.translationInvariant_term_diagonal hN]
    congr 1
    funext σ
    dsimp only
    have h0 : i + Fin.castLE hN (0 : Fin 2) = i := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt i.isLt]
    have h1 : i + Fin.castLE hN (1 : Fin 2) = i + 1 := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N)]
    rw [h0, h1]
  rw [isingHamiltonian, ManyBody.LocalInteraction.hamiltonian]
  simp_rw [hterm]
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    simp [Matrix.sum_apply, Finset.sum_neg_distrib]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hστ]

/-- Bridge: on a periodic ring of \(N \ge 2\) qubits,
\(H_{\mathrm{Ising}, N} + N I = 2 H^{(2)}_{\mathrm{parent}}(A_{\mathrm{GHZ}})\).
Source: arXiv:2011.12127, lines 1194--1196 and line 2205. -/
theorem isingHamiltonian_add_eq_parentHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    isingHamiltonian N + (N : ℂ) • 1 =
      (2 : ℂ) • (parentRingInteraction ghzTensor 2 N).hamiltonian :=
  hamiltonian_translationInvariant_add_eq_smul_parentHamiltonian hN <| by
    rw [← isingTwoSite_shift_eq_parentInteraction, map_smul, map_add, LinearMap.toMatrix'_id,
      smul_smul]
    norm_num

/-! ### Ground energy and twofold-degenerate ground space -/

/-- The ground space of the periodic ferromagnetic Ising Hamiltonian at energy
\(-N\) is the span of the two constant configurations \(\ket{0}^{\otimes N}\)
and \(\ket{1}^{\otimes N}\), and coincides with
\(\ker(H_{\mathrm{Ising}, N} + N I)\). Source: arXiv:2011.12127, line 2205. -/
theorem isingHamiltonian_groundSpace_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ManyBody.groundSpace (isingHamiltonian N) (-(N : ℝ)) =
      Submodule.span ℂ
        ({WithLp.toLp 2 (constantKet 0 N), WithLp.toLp 2 (constantKet 1 N)} :
          Set (EuclideanSpace ℂ (Fin N → Fin 2))) := by
  have hgs := groundSpace_neg_eq_of_add_eq_smul_parentHamiltonian (c := N) (s := 2) two_ne_zero
    (by simpa using isingHamiltonian_add_eq_parentHamiltonian hN)
  rw [hgs, groundSpace_hamiltonian_parentRingInteraction_eq_map_chainGroundSpace ghzTensor hN,
    ghz_chainGroundSpace_two_eq_constant_span hN, Submodule.map_span]
  rw [Set.image_insert_eq, Set.image_singleton]
  rfl

/-- On a ring of \(N \ge 2\) qubits, the kernel of \(H_{\mathrm{Ising}, N} + N I\)
on coefficient vectors is \(\operatorname{span}\{\ket{0}^{\otimes N},
\ket{1}^{\otimes N}\}\). -/
theorem isingHamiltonian_ker_add_eq_span {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    LinearMap.ker (Matrix.toLin' (isingHamiltonian N + (N : ℂ) • 1)) =
      Submodule.span ℂ
        ({constantKet 0 N, constantKet 1 N} : Set (NSiteSpace (Fin 2) N)) := by
  rw [isingHamiltonian_add_eq_parentHamiltonian hN, map_smul,
    LinearMap.ker_smul _ _ (by norm_num : (2 : ℂ) ≠ 0),
    ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace ghzTensor hN,
    ghz_chainGroundSpace_two_eq_constant_span hN]

/-- The ground space of the periodic ferromagnetic Ising Hamiltonian on
\(N \ge 2\) qubits is two-dimensional. Source: arXiv:2011.12127, line 2205. -/
theorem isingHamiltonian_groundSpace_finrank {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Module.finrank ℂ (ManyBody.groundSpace (isingHamiltonian N) (-(N : ℝ))) = 2 := by
  rw [isingHamiltonian_groundSpace_eq hN]
  have hli : LinearIndependent ℂ
      (fun a : Fin 2 => WithLp.toLp 2 (constantKet a N)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h01 : (fun _ : Fin N => (0 : Fin 2)) ≠ (fun _ : Fin N => (1 : Fin 2)) := by
      intro h
      have := congrFun h ⟨0, by omega⟩
      simp at this
    have hev := congrArg (fun v : EuclideanSpace ℂ (Fin N → Fin 2) =>
      v (fun _ : Fin N => i)) hg
    fin_cases i
    · simpa [Fin.sum_univ_two, constantKet, Pi.single_apply, h01] using hev
    · simpa [Fin.sum_univ_two, constantKet, Pi.single_apply, h01.symm] using hev
  have hrange : Set.range (fun a : Fin 2 => WithLp.toLp 2 (constantKet a N)) =
      {WithLp.toLp 2 (constantKet 0 N), WithLp.toLp 2 (constantKet 1 N)} := by
    ext v
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      eq_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- The ground energy \(-N\) is attained on every ring of \(N \ge 2\) qubits. -/
theorem isingHamiltonian_hasEigenvalue_ground {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (isingHamiltonian N)) (-(N : ℂ)) := by
  simpa using hasEigenvalue_of_eigenspace_finrank_ne_zero
    (T := Matrix.toEuclideanLin (isingHamiltonian N)) (μ := ((-(N : ℝ) : ℝ) : ℂ))
    ((isingHamiltonian_groundSpace_finrank hN).trans_ne two_ne_zero)

/-! ### Exact periodic spectral gap -/

/-- The set of domain-wall bonds of a periodic bitstring \(\sigma\): bonds
\((i, i + 1)\) across which \(\sigma_i \neq \sigma_{i+1}\). -/
private def domainWalls {N : ℕ} [NeZero N] (σ : Fin N → Fin 2) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => σ i ≠ σ (i + 1)

/-- The Ising energy of a periodic bitstring \(\sigma\) is
\(-N + 2 |\mathrm{domainWalls}(\sigma)|\). -/
private lemma isingEnergy_eq_domainWalls {N : ℕ} [NeZero N] (σ : Fin N → Fin 2) :
    (-∑ i : Fin N, (-1 : ℂ) ^ ((σ i).val + (σ (i + 1)).val)) =
      -(N : ℂ) + 2 * ((domainWalls σ).card : ℂ) := by
  have hterm (i : Fin N) :
      -((-1 : ℂ) ^ ((σ i).val + (σ (i + 1)).val)) =
        -1 + if σ i ≠ σ (i + 1) then (2 : ℂ) else 0 := by
    generalize σ i = a
    generalize σ (i + 1) = b
    fin_cases a <;> fin_cases b <;> norm_num
  rw [← Finset.sum_neg_distrib]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul, domainWalls]
  ring

/-- Every periodic bitstring has an even number of domain walls, because
\((-1)^{|\mathrm{domainWalls}(\sigma)|} = \prod_i (-1)^{\sigma_i + \sigma_{i+1}}
= \bigl(\prod_i (-1)^{\sigma_i}\bigr)^2 = 1\). -/
private lemma even_card_domainWalls {N : ℕ} [NeZero N] (σ : Fin N → Fin 2) :
    Even (domainWalls σ).card := by
  have hprod : (-1 : ℂ) ^ (domainWalls σ).card = 1 := by
    have hfactor (i : Fin N) :
        (-1 : ℂ) ^ ((σ i).val + (σ (i + 1)).val) =
          if σ i ≠ σ (i + 1) then (-1 : ℂ) else 1 := by
      generalize σ i = a
      generalize σ (i + 1) = b
      fin_cases a <;> fin_cases b <;> norm_num
    have h1 : ∏ i : Fin N, (-1 : ℂ) ^ ((σ i).val + (σ (i + 1)).val) =
        (-1 : ℂ) ^ (domainWalls σ).card := by
      simp_rw [hfactor]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, domainWalls]
    have h2 : ∏ i : Fin N, (-1 : ℂ) ^ ((σ i).val + (σ (i + 1)).val) = 1 := by
      simp_rw [pow_add]
      rw [Finset.prod_mul_distrib]
      have hshift : (∏ i : Fin N, (-1 : ℂ) ^ (σ (i + 1)).val) =
          ∏ i : Fin N, (-1 : ℂ) ^ (σ i).val :=
        Fintype.prod_equiv (Equiv.addRight (1 : Fin N)) _ _ fun _ => rfl
      rw [hshift, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      generalize σ i = a
      fin_cases a <;> norm_num
    exact h1.symm.trans h2
  rcases Nat.even_or_odd (domainWalls σ).card with h | h
  · exact h
  · rw [h.neg_one_pow] at hprod
    norm_num at hprod

/-- On a ring of \(N \ge 2\) qubits the periodic ferromagnetic Ising Hamiltonian is diagonal
with real entries \(-N + 2 |\mathrm{domainWalls}(\sigma)|\). -/
private lemma isingHamiltonian_eq_diagonal_domainWalls {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    isingHamiltonian N = Matrix.diagonal fun σ =>
      ((-(N : ℝ) + 2 * ((domainWalls σ).card : ℝ) : ℝ) : ℂ) := by
  rw [isingHamiltonian_eq_diagonal hN]
  congr 1
  funext σ
  rw [isingEnergy_eq_domainWalls]
  push_cast
  rfl

/-- A constant configuration with one flipped spin has exactly two domain walls on a ring of
\(N \ge 2\) qubits. -/
private lemma card_domainWalls_update {N : ℕ} [NeZero N] (hN : 2 ≤ N) {a b : Fin 2}
    (hab : a ≠ b) : (domainWalls (Function.update (fun _ : Fin N ↦ a) 0 b)).card = 2 := by
  let σ₁ : Fin N → Fin 2 := Function.update (fun _ => a) 0 b
  have h1ne0 : (1 : Fin N) ≠ 0 := Fin.one_ne_zero_of_two_le hN
  have hneg1ne0 : (-1 : Fin N) ≠ 0 := by
    intro h
    exact h1ne0 (neg_eq_zero.mp h)
  have hdw : domainWalls σ₁ = {0, -1} := by
    ext i
    simp only [domainWalls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hi0 : i = 0
    · subst hi0
      simp [σ₁, h1ne0, hab.symm]
    · by_cases hi1 : i + 1 = 0
      · have heq : i = -1 := eq_neg_of_add_eq_zero_left hi1
        simp [σ₁, heq, hneg1ne0, hab]
      · have hne : i ≠ -1 := fun h => hi1 (by rw [h, neg_add_cancel])
        simp [σ₁, hi0, hi1, hne]
  exact hdw ▸ Finset.card_pair hneg1ne0.symm

/-- Every eigenvalue of the periodic ferromagnetic Ising Hamiltonian on
\(N \ge 2\) qubits is real and at least \(-N\). -/
theorem isingHamiltonian_eigenvalue_ge {N : ℕ} [NeZero N] (hN : 2 ≤ N) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toEuclideanLin (isingHamiltonian N)) μ) :
    μ.im = 0 ∧ -(N : ℝ) ≤ μ.re := by
  rw [isingHamiltonian_eq_diagonal_domainWalls hN,
    ManyBody.hasEigenvalue_toEuclideanLin_diagonal_iff] at hμ
  obtain ⟨σ, rfl⟩ := hμ
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; simp⟩

/-- On a ring of \(N \ge 2\) qubits, \(-N + 4\) is an eigenvalue of the periodic
ferromagnetic Ising Hamiltonian, attained at a single spin flip. -/
theorem isingHamiltonian_hasEigenvalue_firstExcited {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (isingHamiltonian N)) (-(N : ℂ) + 4) := by
  rw [isingHamiltonian_eq_diagonal_domainWalls hN,
    ManyBody.hasEigenvalue_toEuclideanLin_diagonal_iff]
  have hσ := card_domainWalls_update hN zero_ne_one
  exact ⟨_, by rw [hσ]; norm_num⟩

/-- On a periodic ring of \(N \ge 2\) qubits, the exact spectral gap of the
ferromagnetic Ising Hamiltonian above its ground energy \(-N\) is \(4\):
`ManyBody.IsGapped (isingHamiltonian N) (-N) Δ` holds if and only if
\(\Delta \le 4\). -/
theorem isingHamiltonian_isGapped_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ} :
    ManyBody.IsGapped (isingHamiltonian N) (-(N : ℝ)) Δ ↔ Δ ≤ 4 := by
  rw [isingHamiltonian_eq_diagonal_domainWalls hN, ManyBody.isGapped_diagonal_iff]
  constructor
  · rintro ⟨-, h⟩
    have hσ := card_domainWalls_update hN zero_ne_one
    have h1 := h (Function.update (fun _ => 0) 0 1)
    rw [hσ] at h1
    rcases h1 with h1 | h1 <;> push_cast at h1 <;> linarith
  · refine fun hΔ => ⟨⟨fun _ => 0, by simp [domainWalls]⟩, fun σ => ?_⟩
    obtain ⟨k, hk⟩ := even_card_domainWalls σ
    rcases k.eq_zero_or_pos with h0 | hpos
    · exact .inl (by simp [hk, h0])
    · have hcard : (2 : ℝ) ≤ (domainWalls σ).card := by exact_mod_cast (by omega)
      exact .inr (by linarith)

/-- On a periodic ring of \(N \ge 2\) qubits, the ferromagnetic Ising Hamiltonian
is gapped at ground energy \(-N\) with spectral gap at least \(4\). -/
theorem isingHamiltonian_isGapped {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ManyBody.IsGapped (isingHamiltonian N) (-(N : ℝ)) 4 :=
  (isingHamiltonian_isGapped_iff hN).mpr le_rfl

/-! ### Instability under a longitudinal field -/

/-- The matrix of \(Z\) at site \(i\) is diagonal with entries \((-1)^{\sigma_i}\). -/
private lemma siteOperator_pauliZ_toMatrix'_eq_diagonal {N : ℕ} (i : Fin N) :
    LinearMap.toMatrix' (siteOperator (N := N) (SpinCover.pauli 2) i) =
      Matrix.diagonal fun σ : Fin N → Fin 2 => (-1 : ℂ) ^ (σ i).val := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => funext fun σ => ?_
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix',
    Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, siteOperator_apply, Fin.sum_univ_two]
  have h (a : Fin 2) (ha : σ i = a) : Function.update σ i a = σ := by
    rw [← ha, Function.update_eq_self]
  rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with h0 | h1
  · simp [h0, h 0 h0, SpinCover.pauli_two]
  · simp [h1, h 1 h1, SpinCover.pauli_two]

/-- In a longitudinal field the Ising Hamiltonian is diagonal; the energy of \(\sigma\) exceeds
that of \(1\cdots1\) by twice the number of domain walls plus \(2\varepsilon\) for each
zero of \(\sigma\). -/
private lemma isingHamiltonian_add_field_eq_diagonal {N : ℕ} [NeZero N] (hN : 2 ≤ N) (ε : ℝ) :
    isingHamiltonian N + (ε : ℂ) • ∑ i, LinearMap.toMatrix' (siteOperator (N :=
        N) (SpinCover.pauli 2) i) =
      Matrix.diagonal fun σ => ((-(N * (1 + ε)) + 2 * ((domainWalls σ).card : ℝ) +
        2 * ε * ((Finset.univ.filter fun i => σ i = 0).card : ℝ) : ℝ) : ℂ) := by
  simp_rw [isingHamiltonian_eq_diagonal_domainWalls hN, siteOperator_pauliZ_toMatrix'_eq_diagonal]
  have hsum (σ : Fin N → Fin 2) : ∑ i, (-1 : ℂ) ^ (σ i).val =
      -(N : ℂ) + 2 * ((Finset.univ.filter fun i => σ i = 0).card : ℂ) := by
    have hterm i : (-1 : ℂ) ^ (σ i).val = -1 + if σ i = 0 then 2 else 0 := by
      generalize σ i = a
      fin_cases a <;> norm_num
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite]
    simp [mul_comm]
  ext σ τ
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [hsum, smul_eq_mul]
    push_cast
    ring
  · simp

/-- In the field \(\varepsilon\sum_iZ_i\), \(\varepsilon>0\), every configuration other than
\(1\cdots1\) has an excitation energy of at least \(\min(2\varepsilon N, 4+2\varepsilon)\). -/
private lemma min_le_field_excitation {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε)
    {σ : Fin N → Fin 2} (hσ : σ ≠ fun _ => 1) :
    min (2 * ε * N) (4 + 2 * ε) ≤ 2 * ((domainWalls σ).card : ℝ) +
      2 * ε * ((Finset.univ.filter fun i => σ i = 0).card : ℝ) := by
  obtain ⟨j, hj⟩ : ∃ j, σ j = 0 := by
    by_contra! h
    exact hσ (funext fun i => (Fin.exists_fin_two.mp ⟨σ i, rfl⟩).resolve_left (h i))
  obtain ⟨k, hk⟩ := even_card_domainWalls σ
  rcases k.eq_zero_or_pos with h0 | hpos
  · have hconst i : σ (i + 1) = σ i := by
      have : i ∉ domainWalls σ := by
        rw [Finset.card_eq_zero.mp (by omega : (domainWalls σ).card = 0)]
        exact Finset.notMem_empty i
      simpa [domainWalls, eq_comm] using this
    have hall i : σ i = σ 0 := by
      have hnat (n : ℕ) (hn : n < N) : σ ⟨n, hn⟩ = σ 0 := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [← ih (by omega), ← hconst ⟨n, by omega⟩]
          exact congrArg σ (Fin.ext (Fin.val_add_one_of_lt' (i := ⟨n, by omega⟩) hn).symm)
      exact hnat i.val i.isLt
    refine (min_le_left _ _).trans ?_
    simp [hall, (hall j).symm.trans hj, hk, h0]
  · refine (min_le_right _ _).trans ?_
    have hwalls : (2 : ℝ) ≤ (domainWalls σ).card := by exact_mod_cast (by omega)
    have hzeros : (1 : ℝ) ≤ (Finset.univ.filter fun i => σ i = 0).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    nlinarith

/-- **The parent Hamiltonian of the GHZ state is not stable.** In an arbitrarily weak field
\(\varepsilon \sum_i Z_i\), \(\varepsilon > 0\), the two ground states of the Ising ring split:
the ground space is spanned by \(\ket{1}^{\otimes N}\) alone, the gap is exactly
\(\min(2\varepsilon N, 4 + 2\varepsilon)\), and \(\ket{0}^{\otimes N}\) has energy
\(2\varepsilon N\) above the ground energy, which is unbounded in \(N\). Source:
arXiv:2011.12127, line 2205 ("whose two-fold degenerate ground space is susceptible to small
perturbations"). -/
theorem isingHamiltonian_add_field_unstable {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ε : ℝ}
    (hε : 0 < ε) :
    let H := isingHamiltonian N +
      (ε : ℂ) • ∑ i, LinearMap.toMatrix' (siteOperator (N := N) (SpinCover.pauli 2) i)
    let E₀ : ℝ := -(N * (1 + ε))
    (∀ Δ : ℝ, ManyBody.IsGapped H E₀ Δ ↔ Δ ≤ min (2 * ε * N) (4 + 2 * ε)) ∧
      ManyBody.groundSpace H E₀ = Submodule.span ℂ {WithLp.toLp 2 (constantKet 1 N)} ∧
      WithLp.toLp 2 (constantKet 0 N) ∈ ManyBody.groundSpace H (E₀ + 2 * ε * N) := by
  dsimp only
  rw [isingHamiltonian_add_field_eq_diagonal hN]
  have hwall (a : Fin 2) : (domainWalls fun _ : Fin N => a).card = 0 := by simp [domainWalls]
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmin : 0 < min (2 * ε * N) (4 + 2 * ε) := lt_min (by positivity) (by positivity)
  refine ⟨fun Δ => ?_, ?_, ?_⟩
  · rw [ManyBody.isGapped_diagonal_iff]
    refine ⟨fun ⟨_, h⟩ => le_min ?_ ?_, fun hΔ => ⟨⟨fun _ => 1, by simp [hwall]⟩, fun σ => ?_⟩⟩
    · have h1 := h fun _ => 0
      simp only [hwall, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
      have : 0 < 2 * ε * N := by positivity
      rcases h1 with h1 | h1 <;> push_cast at h1 <;> linarith
    · have h1 := h (Function.update (fun _ => 1) 0 0)
      have hzero : (Finset.univ.filter fun i : Fin N =>
          Function.update (fun _ => (1 : Fin 2)) 0 0 i = 0) = {0} := by
        ext i
        by_cases hi : i = 0 <;> simp [hi]
      rw [card_domainWalls_update hN one_ne_zero, hzero, Finset.card_singleton] at h1
      rcases h1 with h1 | h1 <;> push_cast at h1 <;> linarith
    · by_cases hσ : σ = fun _ => 1
      · exact .inl (by simp [hσ, hwall])
      · exact .inr (by linarith [min_le_field_excitation hε hσ])
  · ext ψ
    rw [ManyBody.mem_groundSpace_diagonal_iff, Submodule.mem_span_singleton]
    constructor
    · refine fun h => ⟨ψ fun _ => 1, ?_⟩
      ext σ
      by_cases hσ : σ = fun _ => 1
      · simp [hσ, constantKet]
      · rw [h σ (by
          rw [Ne, Complex.ofReal_inj]
          linarith [min_le_field_excitation hε hσ])]
        simp [constantKet, hσ]
    · rintro ⟨c, rfl⟩ σ hσ
      have hne : σ ≠ fun _ => 1 := by
        rintro rfl
        exact hσ (by simp [hwall])
      simp [constantKet, hne]
  · rw [ManyBody.mem_groundSpace_diagonal_iff]
    intro σ hσ
    have hne : σ ≠ fun _ => 0 := by
      rintro rfl
      exact hσ (by simp [hwall])
    simp [constantKet, hne]

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- Let a projection of rank two commute with a diagonal matrix. If the energies on its range are
within `ε` of `e` and those on its kernel are at least `e + γ` with `ε < γ`, the two lowest
energies differ by at most `2 ε`. -/
private lemma le_two_mul_of_patch {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ} {k₀ : n}
    {Δ e ε γ : ℝ} (hd : ∀ k, k ≠ k₀ → d k₀ + Δ ≤ d k) (hΔ : 0 ≤ Δ) (hεγ : ε < γ)
    {P : Matrix n n ℂ} (hP : IsStarProjection P) (hc : Commute (diagonal fun k ↦ (d k : ℂ)) P)
    (htr : P.trace = 2) (hnorm : ‖(diagonal (fun k ↦ (d k : ℂ)) - (e : ℂ) • 1) * P‖ ≤ ε)
    (hrest : ((e + γ : ℝ) : ℂ) • (1 - P) ≤ diagonal (fun k ↦ (d k : ℂ)) * (1 - P)) :
    Δ ≤ 2 * ε := by
  -- a basis vector that is not in the kernel of the projection has an energy near `e`
  have hnear (k : n) (hk : P k k ≠ 0) : |d k - e| ≤ ε := by
    have hcol : 0 < ‖WithLp.toLp 2 (P.col k)‖ := norm_pos_iff.mpr fun h0 ↦ hk <| by
      simpa using congrArg (fun v : EuclideanSpace ℂ n ↦ v k) h0
    have hPP : P *ᵥ P.col k = P.col k := by
      ext j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congrFun (congrFun hP.isIdempotentElem.eq j) k
    have hmul : ((diagonal (fun k ↦ (d k : ℂ)) - (e : ℂ) • 1) * P) *ᵥ P.col k =
        ((d k - e : ℝ) : ℂ) • P.col k := by
      rw [← Matrix.mulVec_mulVec, hPP]
      ext j
      have := congrFun (congrFun hc.eq j) k
      rw [diagonal_mul, mul_diagonal] at this
      simp [Matrix.sub_mulVec, mulVec_diagonal, Matrix.smul_mulVec, this]
      ring
    have h : ‖WithLp.toLp 2 (((diagonal (fun k ↦ (d k : ℂ)) - (e : ℂ) • 1) * P) *ᵥ P.col k)‖ ≤ _ :=
      Matrix.l2_opNorm_mulVec ((diagonal (fun k ↦ (d k : ℂ)) - (e : ℂ) • 1) * P)
      (WithLp.toLp 2 (P.col k))
    rw [hmul, WithLp.toLp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h
    exact le_of_mul_le_mul_right (h.trans (by gcongr)) hcol
  have hdiag {A B : Matrix n n ℂ} (h : A ≤ B) (k : n) : A k k ≤ B k k := by
    simpa using (Matrix.le_iff.mp h).diag_nonneg (i := k)
  have h1 (k : n) : 0 ≤ 1 - P k k := by simpa using hdiag hP.one_sub.nonneg k
  obtain ⟨k, hk, hkP⟩ : ∃ k, k ≠ k₀ ∧ P k k ≠ 0 := by
    by_contra! H
    have : P k₀ k₀ = 2 := by
      rw [← htr]
      exact (Finset.sum_eq_single (f := fun k ↦ P k k) k₀ (fun k _ hk ↦ H k hk) (by simp)).symm
    have h2 := h1 k₀
    rw [this, Complex.le_def] at h2
    norm_num at h2
  have h2 := abs_le.mp (hnear k hkP)
  have h3 : P k₀ k₀ ≠ 0 := by
    intro h0
    have h4 := hdiag hrest k₀
    rw [diagonal_mul, Matrix.smul_apply, Matrix.sub_apply, h0] at h4
    simp only [Matrix.one_apply_eq, sub_zero, smul_eq_mul, mul_one, Complex.real_le_real] at h4
    linarith [hd k hk]
  linarith [hd k hk, abs_le.mp (hnear k₀ h3)]

/-- **The conclusion of the stability theorem fails for the GHZ parent Hamiltonian.** For every
field strength \(\varepsilon>0\) and all long rings there is no patch of the spectrum of dimension
two, the dimension of the ground space at \(\varepsilon=0\), whose width tends to zero with the
length and which is separated from the rest of the spectrum by a gap independent of the length.
Such a patch is the conclusion of Michalakis and Zwolak, arXiv:1109.1588, Theorem
`thm:main_result` (`ManyBody.exists_gap_stability`). Source: arXiv:2011.12127, line 2205. -/
theorem eventually_not_exists_isingHamiltonian_add_field_patch {ε : ℝ} (hε : 0 < ε) {γ : ℝ}
    (hγ : 0 < γ) {w : ℕ → ℝ} (hw : Filter.Tendsto w Filter.atTop (nhds 0)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ [NeZero N],
      let H := isingHamiltonian N +
        (ε : ℂ) • ∑ i, LinearMap.toMatrix' (siteOperator (N := N) (SpinCover.pauli 2) i)
      ¬ ∃ (P : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) (e : ℝ), IsStarProjection P ∧
        Commute H P ∧ P.trace = 2 ∧ ‖(H - (e : ℂ) • 1) * P‖ ≤ w N ∧
        ((e + γ : ℝ) : ℂ) • (1 - P) ≤ H * (1 - P) := by
  filter_upwards [hw.eventually_lt_const hγ, hw.eventually_lt_const hε,
    hw.eventually_lt_const one_pos, Filter.eventually_ge_atTop 2] with N h1 h2 h3 hN _
  dsimp only
  rintro ⟨P, e, hP, hc, htr, hnorm, hrest⟩
  rw [isingHamiltonian_add_field_eq_diagonal hN] at hc hnorm hrest
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hmin : 0 < min (2 * ε * N) (4 + 2 * ε) := lt_min (by positivity) (by positivity)
  have := le_two_mul_of_patch (k₀ := fun _ ↦ 1) (Δ := min (2 * ε * N) (4 + 2 * ε)) (fun σ hσ ↦ by
    have h0 : (domainWalls fun _ : Fin N => (1 : Fin 2)).card = 0 := by simp [domainWalls]
    simp only [h0, one_ne_zero, Finset.filter_false, Finset.card_empty]
    push_cast
    linarith [min_le_field_excitation hε hσ]) hmin.le h1 hP hc htr hnorm hrest
  rcases min_le_iff.mp this with h | h <;> nlinarith

end MPSTensor

end
