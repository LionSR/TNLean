/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Combinatorics.TupleEquiv
import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.Examples.GHZ.GHZParentHamiltonian
import TNLean.MPS.Examples.Spin.SpinOperator
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.ShiftedParentHamiltonian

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

## References
* [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- Cirac, Pérez-García,
  Schuch, Verstraete, *Matrix product states and projected entangled pair
  states: Concepts, symmetries, theorems*, lines 1194--1196 and line 2205.
* [arXiv:1210.6613](https://arxiv.org/abs/1210.6613) -- Fernández-González,
  Wolf, Sanz, Pérez-García, *Frustration free gapless Hamiltonians for matrix
  product states*, Section 3, lines 432--455.
-/

open scoped Matrix BigOperators InnerProductSpace ComplexConjugate ComplexOrder
open Matrix Finset

noncomputable section

namespace MPSTensor

/-! ### The two-site ferromagnetic Ising interaction -/

/-- The two-site operator \(Z \otimes Z = \sigma^z_0 \sigma^z_1\) acting on
two-qubit coefficient vectors. -/
def isingZZ : NSiteSpace (Fin 2) 2 →ₗ[ℂ] NSiteSpace (Fin 2) 2 :=
  siteOperator pauliZ 0 ∘ₗ siteOperator pauliZ 1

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
    simp [pauliZ]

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
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_apply, Matrix.mulVec_diagonal, isingZZ_apply]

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
  rw [ghz_groundSpace_two_eq_span]
  apply le_antisymm
  · refine Submodule.span_le.mpr fun v hv => ?_
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, one_smul]
    ext s
    rw [Matrix.eq_vecCons_fin_two s, isingZZ_apply]
    generalize s 0 = a
    generalize s 1 = b
    rcases hv with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp [twoSiteKet_apply_vec]
  · intro v hv
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv
    have h01 : v ![0, 1] = 0 := by
      have h := congrFun hv ![0, 1]
      simp only [isingZZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_mul, one_mul] at h
      linear_combination -h / 2
    have h10 : v ![1, 0] = 0 := by
      have h := congrFun hv ![1, 0]
      simp only [isingZZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.val_one, Fin.val_zero, add_zero, pow_one, neg_mul, one_mul] at h
      linear_combination -h / 2
    have hdecomp : v = v ![0, 0] • twoSiteKet 0 0 + v ![1, 1] • twoSiteKet 1 1 := by
      ext s
      rw [Matrix.eq_vecCons_fin_two s]
      generalize s 0 = a
      generalize s 1 = b
      fin_cases a <;> fin_cases b <;>
        simp [twoSiteKet_apply_vec, h01, h10]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The two-site parent interaction of `ghzTensor` is \(\tfrac12(I - Z \otimes Z)\),
the orthogonal projector onto the \(-1\) eigenspace of \(Z \otimes Z\).
Source: arXiv:2011.12127, lines 1194--1196 and line 2205; arXiv:1210.6613,
lines 449--455. -/
theorem ghz_parentInteraction_two_eq :
    parentInteraction ghzTensor 2 = (1 / 2 : ℂ) • (LinearMap.id - isingZZ) := by
  set Q : NSiteSpace (Fin 2) 2 →ₗ[ℂ] NSiteSpace (Fin 2) 2 :=
    (1 / 2 : ℂ) • (LinearMap.id - isingZZ) with hQ
  set e := WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin 2) 2)
  set G := (groundSpace ghzTensor 2).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
  have hker : ∀ u, u ∈ G ↔ Q (e u) = 0 := fun u => by
    rw [mem_map_groundSpace_iff, ghz_groundSpace_two_eq_eigenspace, Module.End.mem_eigenspace_iff,
      one_smul, hQ]
    constructor
    · intro h
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
      change (1 / 2 : ℂ) • (e u - isingZZ (e u)) = 0
      rw [h, sub_self, smul_zero]
    · intro h
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply] at h
      have hsub : e u - isingZZ (e u) = 0 :=
        (smul_eq_zero.mp h).resolve_left (by norm_num)
      exact (sub_eq_zero.mp hsub).symm
  have hQsymm : ∀ f g : NSiteSpace (Fin 2) 2,
      ∑ s, conj (f s) * Q g s = ∑ s, conj (Q f s) * g s := fun f g => by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hQ, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, isingZZ_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, map_sub, map_div₀, map_one, map_ofNat,
      map_pow, map_neg]
    ring
  have hQidem : ∀ v, Q (Q v) = Q v := fun v => by
    have hsq : isingZZ (isingZZ v) = v := LinearMap.congr_fun isingZZ_comp_self v
    simp only [hQ, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
      map_sub, hsq]
    module
  have hperp : ∀ v, e.symm (Q v) ∈ Gᗮ := fun v => by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have h := hQsymm (e u) v
    rw [(hker u).1 hu] at h
    rw [← e.symm_apply_apply u, inner_withLpLinearEquiv_symm, h]
    simp
  have hin : ∀ v, e.symm v - e.symm (Q v) ∈ G := fun v => by
    rw [hker, ← map_sub, e.apply_symm_apply, map_sub, hQidem v, sub_self]
  refine LinearMap.ext fun v => ?_
  change e (Gᗮ.starProjection (e.symm v)) = Q v
  rw [← Submodule.eq_starProjection_of_mem_orthogonal (hperp v)
    (Submodule.le_orthogonal_orthogonal G (hin v)) |>.symm, e.apply_symm_apply]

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
bond \((i, i + 1)\). -/
noncomputable abbrev isingRingInteraction (N : ℕ) [NeZero N] :=
  ManyBody.Interaction.translationInvariant (α := Fin 2) N
    (LinearMap.toMatrix' isingTwoSite)

/-- Source: arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`
lines 1194--1196 and line 2205. The periodic ferromagnetic Ising Hamiltonian
\(H_{\mathrm{Ising}, N} = -\sum_{i=0}^{N-1} Z_i Z_{i+1}\) on a ring of \(N\)
qubits. -/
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
  rw [isingHamiltonian, ManyBody.Interaction.hamiltonian]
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
      (2 : ℂ) • (parentRingInteraction ghzTensor 2 N).hamiltonian := by
  have hloc : LinearMap.toMatrix' isingTwoSite + 1 =
      (2 : ℂ) • LinearMap.toMatrix' (parentInteraction ghzTensor 2) := by
    rw [← isingTwoSite_shift_eq_parentInteraction, map_smul, map_add, LinearMap.toMatrix'_id,
      smul_smul]
    norm_num
  have hsum :
      (ManyBody.Interaction.translationInvariant (α := Fin 2) N
          (LinearMap.toMatrix' isingTwoSite + 1)).hamiltonian =
        isingHamiltonian N + (N : ℂ) • 1 := by
    simp only [ManyBody.Interaction.hamiltonian,
      ManyBody.Interaction.translationInvariant_term_add,
      ManyBody.Interaction.translationInvariant_term_one hN, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
    rfl
  rw [← hsum, hloc, ManyBody.Interaction.hamiltonian_translationInvariant_smul]

/-! ### Ground energy and twofold-degenerate ground space -/

/-- Every eigenvalue of the periodic ferromagnetic Ising Hamiltonian on
\(N \ge 2\) qubits is real and at least \(-N\). -/
theorem isingHamiltonian_eigenvalue_ge {N : ℕ} [NeZero N] (hN : 2 ≤ N) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toEuclideanLin (isingHamiltonian N)) μ) :
    μ.im = 0 ∧ -(N : ℝ) ≤ μ.re := by
  have hlin : Matrix.toLin' (isingHamiltonian N) + (N : ℂ) • LinearMap.id =
      (2 : ℂ) • Matrix.toLin' (parentRingInteraction ghzTensor 2 N).hamiltonian := by
    rw [← Matrix.toLin'_one, ← map_smul, ← map_add,
      isingHamiltonian_add_eq_parentHamiltonian hN, map_smul]
  have hμ' : Module.End.HasEigenvalue (Matrix.toLin' (isingHamiltonian N)) μ := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.ofLp v) ⟨?_, by
      intro h0
      exact hv.2 ((WithLp.ofLp_injective 2) (by simpa using h0))⟩
    rw [Module.End.mem_eigenspace_iff]
    have hve := Module.End.mem_eigenspace_iff.mp hv.1
    exact congrArg WithLp.ofLp hve
  have h := Complex.le_def.1 (neg_le_of_hasEigenvalue_of_add_eq_smul_parentHamiltonian
    hlin (by norm_num [Complex.le_def]) hμ')
  simp only [Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The ground space of the periodic ferromagnetic Ising Hamiltonian at energy
\(-N\) is the span of the two constant configurations \(\ket{0}^{\otimes N}\)
and \(\ket{1}^{\otimes N}\), and coincides with
\(\ker(H_{\mathrm{Ising}, N} + N I)\). Source: arXiv:2011.12127, line 2205. -/
theorem isingHamiltonian_groundSpace_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ManyBody.groundSpace (isingHamiltonian N) (-(N : ℝ)) =
      Submodule.span ℂ
        ({WithLp.toLp 2 (constantKet 0 N), WithLp.toLp 2 (constantKet 1 N)} :
          Set (EuclideanSpace ℂ (Fin N → Fin 2))) := by
  have hgs : ManyBody.groundSpace (isingHamiltonian N) (-(N : ℝ)) =
      ManyBody.groundSpace (parentRingInteraction ghzTensor 2 N).hamiltonian 0 := by
    rw [← ManyBody.groundSpace_sub_smul_one_self (isingHamiltonian N) (-(N : ℝ))]
    have hsub : isingHamiltonian N - ((-(N : ℝ) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) =
        (2 : ℂ) • (parentRingInteraction ghzTensor 2 N).hamiltonian := by
      simpa [sub_neg_eq_add] using isingHamiltonian_add_eq_parentHamiltonian hN
    rw [hsub]
    simpa using ManyBody.groundSpace_smul (c := (2 : ℝ)) (by norm_num)
      (parentRingInteraction ghzTensor 2 N).hamiltonian 0
  rw [hgs, groundSpace_hamiltonian_parentRingInteraction_eq_map_chainGroundSpace ghzTensor
    (by omega) hN, ghz_chainGroundSpace_two_eq_constant_span hN, Submodule.map_span]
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
    ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace ghzTensor (by omega) hN,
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
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have hdim := isingHamiltonian_groundSpace_finrank hN
  change Module.finrank ℂ (Module.End.eigenspace (Matrix.toEuclideanLin (isingHamiltonian N))
    ((-(N : ℝ) : ℝ) : ℂ)) = 2 at hdim
  rw [Complex.ofReal_neg, Complex.ofReal_natCast, hbot, finrank_bot] at hdim
  omega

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

/-- Every eigenvalue of a diagonal matrix is one of its diagonal entries. -/
private lemma hasEigenvalue_toEuclideanLin_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toEuclideanLin (Matrix.diagonal d)) μ) :
    ∃ σ : n, d σ = μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hne : ∃ σ : n, v σ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv.2 (by ext σ; exact h σ)
  obtain ⟨σ, hσ⟩ := hne
  have heq := congrArg (fun w : EuclideanSpace ℂ n => w σ)
    (Module.End.mem_eigenspace_iff.mp hv.1)
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul] at heq
  exact ⟨σ, mul_right_cancel₀ hσ heq⟩

/-- On a periodic ring of \(N \ge 2\) qubits, the ferromagnetic Ising Hamiltonian
is gapped at ground energy \(-N\) with spectral gap at least \(4\). -/
theorem isingHamiltonian_isGapped {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ManyBody.IsGapped (isingHamiltonian N) (-(N : ℝ)) 4 := by
  refine ⟨?_, fun μ hμ => ?_⟩
  · intro hbot
    have hdim := isingHamiltonian_groundSpace_finrank hN
    rw [hbot, finrank_bot] at hdim
    omega
  · rw [isingHamiltonian_eq_diagonal hN] at hμ
    obtain ⟨σ, hσ⟩ := hasEigenvalue_toEuclideanLin_diagonal _ hμ
    rw [isingEnergy_eq_domainWalls] at hσ
    rcases (domainWalls σ).card.eq_zero_or_pos with h0 | hpos
    · left
      rw [← hσ, h0]
      simp
    · right
      obtain ⟨k, hk⟩ := even_card_domainWalls σ
      have hk1 : 1 ≤ k := by omega
      have hcard : 2 ≤ (domainWalls σ).card := by omega
      rw [← hσ, Complex.le_def]
      refine ⟨?_, ?_⟩
      · have hcardR : (2 : ℝ) ≤ ((domainWalls σ).card : ℝ) := by exact_mod_cast hcard
        simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_natCast,
          Complex.ofReal_ofNat, Complex.add_re, Complex.neg_re, Complex.natCast_re,
          Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, Complex.natCast_im, mul_zero,
          sub_zero]
        linarith
      · simp

/-- The single-spin-flip configuration \(\ket{1 0 \cdots 0}\) has exactly two
domain walls on a ring of \(N \ge 2\) qubits, so \(-N + 4\) is an eigenvalue of
the periodic ferromagnetic Ising Hamiltonian. -/
theorem isingHamiltonian_hasEigenvalue_firstExcited {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (isingHamiltonian N)) (-(N : ℂ) + 4) := by
  let σ₁ : Fin N → Fin 2 := Function.update (fun _ => 0) 0 1
  have h1ne0 : (1 : Fin N) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < N)] at hv
    exact one_ne_zero hv
  have hneg1ne0 : (-1 : Fin N) ≠ 0 := by
    intro h
    exact h1ne0 (neg_eq_zero.mp h)
  have hdw : domainWalls σ₁ = {0, -1} := by
    ext i
    simp only [domainWalls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hi0 : i = 0
    · subst hi0
      simp [σ₁, h1ne0]
    · by_cases hi1 : i + 1 = 0
      · have heq : i = -1 := eq_neg_of_add_eq_zero_left hi1
        simp [σ₁, heq, hneg1ne0]
      · have hne : i ≠ -1 := fun h => hi1 (by rw [h, neg_add_cancel])
        simp [σ₁, hi0, hi1, hne]
  have hcard : (domainWalls σ₁).card = 2 := by
    rw [hdw, Finset.card_pair hneg1ne0.symm]
  have heigen : Matrix.toEuclideanLin (isingHamiltonian N)
      (EuclideanSpace.single σ₁ (1 : ℂ)) =
      (-(N : ℂ) + 4) • EuclideanSpace.single σ₁ (1 : ℂ) := by
    rw [isingHamiltonian_eq_diagonal hN]
    ext τ
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    change _ * (EuclideanSpace.single σ₁ (1 : ℂ)) τ = _ * (EuclideanSpace.single σ₁ (1 : ℂ)) τ
    rw [PiLp.single_apply]
    split_ifs with hτ
    · subst hτ
      rw [isingEnergy_eq_domainWalls, hcard]
      norm_num
    · simp
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr heigen, by
      intro h
      have := congrArg (fun w : EuclideanSpace ℂ (Fin N → Fin 2) => w σ₁) h
      simp at this⟩

/-- On a periodic ring of \(N \ge 2\) qubits, the exact spectral gap of the
ferromagnetic Ising Hamiltonian above its ground energy \(-N\) is \(4\):
`ManyBody.IsGapped (isingHamiltonian N) (-N) Δ` holds if and only if
\(\Delta \le 4\). -/
theorem isingHamiltonian_isGapped_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ} :
    ManyBody.IsGapped (isingHamiltonian N) (-(N : ℝ)) Δ ↔ Δ ≤ 4 := by
  constructor
  · intro hgap
    rcases hgap.2 _ (isingHamiltonian_hasEigenvalue_firstExcited hN) with heq | hle
    · norm_num at heq
    · have hre := (Complex.le_def.mp hle).1
      simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_natCast, Complex.add_re,
        Complex.neg_re, Complex.natCast_re, Complex.ofReal_re, Complex.re_ofNat] at hre
      linarith
  · intro hΔ
    exact (isingHamiltonian_isGapped hN).mono hΔ

end MPSTensor

end
