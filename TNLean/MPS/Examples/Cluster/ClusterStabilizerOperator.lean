/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.Examples.Cluster.ClusterParentHamiltonian
import TNLean.MPS.Examples.Cluster.ClusterSourceGroundState
import TNLean.MPS.Examples.Spin.SpinOperator
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.ShiftedParentHamiltonian

/-!
# Cluster state: stabilizer operator identities and exact spectral gap

**Source.** Pérez-García, Verstraete, Wolf, Cirac 2007 (arXiv:quant-ph/0608197),
`Papers/quant-ph_0608197/MPSarchive.tex` lines 374--387: one-dimensional cluster
states are unique ground states of the three-body stabilizer Hamiltonian
\(\sum_i \sigma^z_i \sigma^x_{i+1} \sigma^z_{i+2}\). With the reflected MPS
matrices of Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127,
`Papers/2011.12127/TN-Review-main.tex` lines 2364--2369), each stabilizer has
eigenvalue \(+1\), giving \(H_{\mathrm{cluster}} = -\sum_i Z_i X_{i+1} Z_{i+2}\);
with the matrices displayed in arXiv:quant-ph/0608197, each stabilizer has
eigenvalue \(-1\), giving \(H_{ZXZ} = +\sum_i Z_i X_{i+1} Z_{i+2}\).

**Formalized here.**
* The three-site stabilizer \(K = Z_0 X_1 Z_2\) (`MPSTensor.clusterStabilizer`)
  equals `siteOperator pauliZ 0 ∘ₗ siteOperator pauliX 1 ∘ₗ siteOperator pauliZ 2`
  and is a self-adjoint involution (\(K^2 = I\), \(K^\dagger = K\)).
* The three-site canonical parent interaction satisfies the exact operator
  identities \(\mathrm{parentInteraction}(A_{\mathrm{cl}}, 3) = \tfrac12(I - K)\)
  and \(\mathrm{parentInteraction}(A_{\mathrm{src}}, 3) = \tfrac12(I + K)\).
* On a periodic ring of \(N \ge 3\) qubits, the translation-invariant cluster
  Hamiltonian \(H_{\mathrm{cluster}, N} = -\sum_i Z_i X_{i+1} Z_{i+2}\) satisfies
  \(H_{\mathrm{cluster}, N} + N I = 2 H^{(3)}_{\mathrm{parent}}(A_{\mathrm{cl}})\)
  (and \(-H_{\mathrm{cluster}, N} + N I = 2 H^{(3)}_{\mathrm{parent}}(A_{\mathrm{src}})\)),
  with exact ground energy \(-N\) and unique one-dimensional ground space
  \(\mathbb C\,\ket{V^{(N)}(A_{\mathrm{cl}})}\).
* All translated stabilizers \(K_i\) pairwise commute, so the local parent
  projectors \(P_i = \tfrac12(I - K_i)\) are pairwise commuting orthogonal
  projectors. Every eigenvalue of \(H_{\mathrm{cluster}, N}\) therefore lies in
  \(\{-N + 2k : 0 \le k \le N\}\). Applying a single Pauli \(Z\) flips one
  stabilizer eigenvalue while fixing all others, attaining energy \(-N + 2\).
  Thus both \(H_{\mathrm{cluster}, N}\) and \(H_{ZXZ, N} = -H_{\mathrm{cluster}, N}\)
  have exact periodic spectral gap \(2\).

## Main definitions
* `MPSTensor.clusterRingInteraction`, `MPSTensor.clusterHamiltonian`

## Main results
* `MPSTensor.clusterStabilizer_eq_siteOperator`,
  `MPSTensor.clusterStabilizer_comp_self`,
  `MPSTensor.clusterStabilizer_toMatrix'_isHermitian`
* `MPSTensor.cluster_parentInteraction_three_eq`,
  `MPSTensor.clusterSource_parentInteraction_three_eq`
* `MPSTensor.clusterHamiltonian_add_eq_parentHamiltonian`,
  `MPSTensor.neg_clusterHamiltonian_add_eq_source_parentHamiltonian`
* `MPSTensor.clusterHamiltonian_eigenvalue_ge`,
  `MPSTensor.clusterHamiltonian_groundSpace_eq`,
  `MPSTensor.clusterHamiltonian_groundSpace_finrank`,
  `MPSTensor.clusterHamiltonian_hasEigenvalue_ground`
* `MPSTensor.commute_clusterChainStabilizer`,
  `MPSTensor.commute_parentRingInteraction_term_cluster`,
  `MPSTensor.clusterHamiltonian_eigenvalue_mem`,
  `MPSTensor.clusterHamiltonian_isGapped`,
  `MPSTensor.clusterHamiltonian_hasEigenvalue_firstExcited`,
  `MPSTensor.clusterHamiltonian_isGapped_iff`,
  `MPSTensor.neg_clusterHamiltonian_isGapped_iff`

## References
* [arXiv:quant-ph/0608197](https://arxiv.org/abs/quant-ph/0608197) --
  Pérez-García, Verstraete, Wolf, Cirac, *Matrix product state representations*,
  local TeX lines 374--387.
* [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- Cirac, Pérez-García,
  Schuch, Verstraete, *Matrix product states and projected entangled pair
  states: Concepts, symmetries, theorems*, lines 2364--2369.
-/

open MPTensor
open scoped Matrix BigOperators InnerProductSpace ComplexConjugate ComplexOrder
open Matrix Finset

noncomputable section

namespace MPSTensor

/-! ### Local stabilizer identities and parent interactions -/

/-- The three-site cluster stabilizer `clusterStabilizer` is the Pauli string
\(Z_0 X_1 Z_2 = \sigma^z \otimes \sigma^x \otimes \sigma^z\). -/
theorem clusterStabilizer_eq_siteOperator :
    clusterStabilizer =
      siteOperator pauliZ 0 ∘ₗ siteOperator pauliX 1 ∘ₗ siteOperator pauliZ 2 := by
  refine LinearMap.ext fun v => funext fun s => ?_
  rw [Matrix.eq_vecCons_fin_three s]
  generalize s 0 = a
  generalize s 1 = b
  generalize s 2 = c
  have hup0 : ∀ x : Fin 2, Function.update ![a, b, c] 0 x = ![x, b, c] := fun x => by
    ext k; fin_cases k <;> rfl
  have hup1 : ∀ x y : Fin 2, Function.update ![x, b, c] 1 y = ![x, y, c] := fun x y => by
    ext k; fin_cases k <;> rfl
  have hup2 : ∀ x y z : Fin 2, Function.update ![x, y, c] 2 z = ![x, y, z] := fun x y z => by
    ext k; fin_cases k <;> rfl
  simp only [clusterStabilizer_apply, LinearMap.comp_apply, siteOperator_apply, Fin.sum_univ_two,
    hup0, hup1, hup2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [pauliZ, pauliX]

/-- Adding `1` twice in `Fin 2` is the identity. -/
private lemma fin2_add_one_add_one (x : Fin 2) : x + 1 + 1 = x := by
  fin_cases x <;> rfl

/-- The three-site cluster stabilizer is an involution: \(K^2 = I\). -/
theorem clusterStabilizer_comp_self :
    clusterStabilizer ∘ₗ clusterStabilizer = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun s => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, clusterStabilizer_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ← mul_assoc, ← pow_add]
  have heven : Even (((s 0).val + (s 2).val) + ((s 0).val + (s 2).val)) :=
    ⟨(s 0).val + (s 2).val, by ring⟩
  have hcfg : ![s 0, s 1 + 1 + 1, s 2] = s := by
    funext k
    fin_cases k
    · rfl
    · exact fin2_add_one_add_one (s 1)
    · rfl
  rw [heven.neg_one_pow, one_mul, hcfg]

/-- The three-site bit flip at the middle qubit, as an involution on
three-qubit configurations. -/
private def flipMid : Equiv.Perm (Fin 3 → Fin 2) :=
  Function.Involutive.toPerm (fun s => ![s 0, s 1 + 1, s 2]) fun s => by
    funext k
    fin_cases k
    · rfl
    · exact fin2_add_one_add_one (s 1)
    · rfl

/-- The three-site cluster stabilizer is symmetric for the \(\ell^2\) pairing
of coefficient vectors. -/
private lemma clusterStabilizer_l2_symm (f g : NSiteSpace (Fin 2) 3) :
    ∑ s, conj (f s) * clusterStabilizer g s =
      ∑ s, conj (clusterStabilizer f s) * g s := by
  rw [← Fintype.sum_equiv flipMid _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmid : ![flipMid s 0, flipMid s 1 + 1, flipMid s 2] = s :=
    flipMid.symm_apply_apply s
  have h0 : flipMid s 0 = s 0 := rfl
  have h2 : flipMid s 2 = s 2 := rfl
  rw [clusterStabilizer_apply, clusterStabilizer_apply, hmid]
  simp only [h0, h2, map_mul, map_pow, map_neg, map_one]
  change conj (f (flipMid s)) * ((-1 : ℂ) ^ ((s 0).val + (s 2).val) * g s) =
    (-1 : ℂ) ^ ((s 0).val + (s 2).val) * conj (f (flipMid s)) * g s
  ring

/-- The three-site cluster stabilizer is self-adjoint (Hermitian in the
computational basis). -/
theorem clusterStabilizer_toMatrix'_isHermitian :
    (LinearMap.toMatrix' clusterStabilizer).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]
  intro f g
  have hinner (u v : EuclideanSpace ℂ (Fin 3 → Fin 2)) :
      ⟪u, v⟫_ℂ = ∑ s, conj (u s) * v s := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have happly (u : EuclideanSpace ℂ (Fin 3 → Fin 2)) :
      WithLp.ofLp (Matrix.toEuclideanLin (LinearMap.toMatrix' clusterStabilizer) u) =
        clusterStabilizer (WithLp.ofLp u) := by
    change (LinearMap.toMatrix' clusterStabilizer) *ᵥ WithLp.ofLp u = _
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rw [hinner, hinner]
  change (∑ s, conj (WithLp.ofLp (Matrix.toEuclideanLin
      (LinearMap.toMatrix' clusterStabilizer) f) s) * g s) =
    ∑ s, conj (f s) * WithLp.ofLp (Matrix.toEuclideanLin
      (LinearMap.toMatrix' clusterStabilizer) g) s
  rw [happly, happly]
  exact (clusterStabilizer_l2_symm (WithLp.ofLp f) (WithLp.ofLp g)).symm

/-- Shared projector identification for a tensor whose three-site ground space
is the \(\varepsilon\)-eigenspace (\(\varepsilon \in \{1, -1\}\)) of
`clusterStabilizer`. -/
private lemma parentInteraction_three_eq_of_eigenspace {D : ℕ} (A : MPSTensor 2 D)
    {ε : ℂ} (hεsq : ε * ε = 1) (hεconj : conj ε = ε)
    (hgs : groundSpace A 3 = Module.End.eigenspace clusterStabilizer ε) :
    parentInteraction A 3 = (1 / 2 : ℂ) • (LinearMap.id - ε • clusterStabilizer) := by
  set Q : NSiteSpace (Fin 2) 3 →ₗ[ℂ] NSiteSpace (Fin 2) 3 :=
    (1 / 2 : ℂ) • (LinearMap.id - ε • clusterStabilizer) with hQ
  set e := WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin 2) 3)
  set G := (groundSpace A 3).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
  have hker : ∀ u, u ∈ G ↔ Q (e u) = 0 := fun u => by
    rw [mem_map_groundSpace_iff, hgs, Module.End.mem_eigenspace_iff, hQ]
    constructor
    · intro h
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
      change (1 / 2 : ℂ) • (e u - ε • clusterStabilizer (e u)) = 0
      rw [h, smul_smul, hεsq, one_smul, sub_self, smul_zero]
    · intro h
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply] at h
      have heq : ε • clusterStabilizer (e u) = e u :=
        (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))).symm
      calc
        clusterStabilizer (e u) = (ε * ε) • clusterStabilizer (e u) := by rw [hεsq, one_smul]
        _ = ε • (ε • clusterStabilizer (e u)) := mul_smul ε ε _
        _ = ε • e u := by rw [heq]
  have hQsymm : ∀ f g : NSiteSpace (Fin 2) 3,
      ∑ s, conj (f s) * Q g s = ∑ s, conj (Q f s) * g s := fun f g => by
    have hK := clusterStabilizer_l2_symm f g
    simp only [hQ, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib, map_mul, map_sub,
      map_div₀, map_one, map_ofNat, hεconj]
    have h1 : (∑ s, conj (f s) * (1 / 2 * g s)) = (1 / 2 : ℂ) * ∑ s, conj (f s) * g s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : (∑ s, conj (f s) * (1 / 2 * (ε * clusterStabilizer g s))) =
        (1 / 2 : ℂ) * ε * ∑ s, conj (f s) * clusterStabilizer g s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h3 : (∑ s, 1 / 2 * conj (f s) * g s) = (1 / 2 : ℂ) * ∑ s, conj (f s) * g s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h4 : (∑ s, 1 / 2 * (ε * conj (clusterStabilizer f s)) * g s) =
        (1 / 2 : ℂ) * ε * ∑ s, conj (clusterStabilizer f s) * g s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2, h3, h4, hK]
  have hQidem : ∀ v, Q (Q v) = Q v := fun v => by
    have hsq : clusterStabilizer (clusterStabilizer v) = v :=
      LinearMap.congr_fun clusterStabilizer_comp_self v
    simp only [hQ, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
      map_sub, hsq, smul_smul]
    ext s
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination ((1 / 4 : ℂ) * v s) * hεsq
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
  rw [← (Submodule.eq_starProjection_of_mem_orthogonal (hperp v)
    (Submodule.le_orthogonal_orthogonal G (hin v))).symm, e.apply_symm_apply]

/-- Bridge: the canonical three-site parent interaction of `clusterTensor` is
the stabilizer projector \(\tfrac12(I - Z_0 X_1 Z_2)\).
Source: arXiv:quant-ph/0608197, local TeX lines 374--387; arXiv:2011.12127,
lines 2364--2369. -/
theorem cluster_parentInteraction_three_eq :
    parentInteraction clusterTensor 3 = (1 / 2 : ℂ) • (LinearMap.id - clusterStabilizer) := by
  simpa only [one_smul] using
    parentInteraction_three_eq_of_eigenspace clusterTensor (ε := 1) (by norm_num) (by simp)
      cluster_groundSpace_three_eq_eigenspace

/-- Bridge: for the matrices `clusterSourceTensor` displayed in
arXiv:quant-ph/0608197, local TeX lines 378--387, the canonical three-site
parent interaction is \(\tfrac12(I + Z_0 X_1 Z_2)\). -/
theorem clusterSource_parentInteraction_three_eq :
    parentInteraction clusterSourceTensor 3 =
      (1 / 2 : ℂ) • (LinearMap.id + clusterStabilizer) := by
  have h := parentInteraction_three_eq_of_eigenspace clusterSourceTensor (ε := -1)
    (by norm_num) (by simp) clusterSource_groundSpace_three_eq_eigenspace_neg_one
  rw [h]
  refine LinearMap.ext fun v => ?_
  simp

/-! ### The periodic cluster stabilizer Hamiltonian -/

/-- The translation-invariant three-body cluster stabilizer interaction on a
periodic ring of \(N\) qubits, placing \(-Z_i X_{i+1} Z_{i+2}\) on each cyclic
three-site window. -/
noncomputable abbrev clusterRingInteraction (N : ℕ) [NeZero N] :=
  ManyBody.Interaction.translationInvariant (α := Fin 2) N
    (LinearMap.toMatrix' (-clusterStabilizer))

/-- Source: arXiv:quant-ph/0608197, `Papers/quant-ph_0608197/MPSarchive.tex`
lines 374--387 (in the \(+1\)-stabilizer convention of `clusterTensor`). The
periodic cluster stabilizer Hamiltonian
\(H_{\mathrm{cluster}, N} = -\sum_{i=0}^{N-1} Z_i X_{i+1} Z_{i+2}\) on a ring of
\(N\) qubits. -/
def clusterHamiltonian (N : ℕ) [NeZero N] : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (clusterRingInteraction N).hamiltonian

/-- The periodic cluster stabilizer Hamiltonian is Hermitian. -/
theorem clusterHamiltonian_isHermitian {N : ℕ} [NeZero N] :
    (clusterHamiltonian N).IsHermitian := by
  refine ManyBody.Interaction.isHermitian_hamiltonian fun i =>
    ManyBody.Interaction.isHermitian_translationInvariant_term ?_ i
  rw [map_neg]
  exact clusterStabilizer_toMatrix'_isHermitian.neg

/-- On a ring of \(N \ge 3\) qubits, placing `clusterStabilizer` on the cyclic
window starting at \(i\) gives the matrix of `clusterChainStabilizer i`. -/
private lemma placeAlong_clusterStabilizer_eq {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : Fin N) :
    ManyBody.placeAlong (X := fun _ : Fin N => Fin 2) (ManyBody.ringWindow hN i)
        (LinearMap.toMatrix' clusterStabilizer) =
      LinearMap.toMatrix' (clusterChainStabilizer i) := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun ψ => funext fun σ => ?_
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_apply,
    ManyBody.placeAlong_mulVec_apply_of _ _ ψ σ (replaceWindow 3 hN i σ)
      (replaceWindow_ringWindow hN i σ)
      (fun τ _ hv => replaceWindow_of_forall_ringWindow_ne hN i σ τ hv)]
  change (Matrix.toLin' (LinearMap.toMatrix' clusterStabilizer))
      (fun τ => ψ (replaceWindow 3 hN i σ τ)) (extractWindow 3 i σ) = _
  rw [Matrix.toLin'_toMatrix', clusterStabilizer_apply, clusterChainStabilizer_apply]
  have h0 : extractWindow 3 i σ 0 = σ i := by
    simp only [extractWindow, Fin.val_zero]
    exact congrArg σ (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have h1 : extractWindow 3 i σ 1 = σ (cyclicForwardSite i 1) := rfl
  have h2 : extractWindow 3 i σ 2 = σ (cyclicForwardSite i 2) := rfl
  rw [h0, h1, h2]
  congr 2
  funext k
  have hNpos : 0 < N := by omega
  have hcfg : replaceWindow 3 hN i σ ![σ i, σ (cyclicForwardSite i 1) + 1,
      σ (cyclicForwardSite i 2)] =
      Function.update σ (cyclicForwardSite i 1) (σ (cyclicForwardSite i 1) + 1) := by
    have hwin : ![σ i, σ (cyclicForwardSite i 1) + 1, σ (cyclicForwardSite i 2)] =
        Function.update (extractWindow 3 i σ) 1 (extractWindow 3 i σ 1 + 1) := by
      funext j
      fin_cases j
      · simpa using h0.symm
      · simp [h1]
      · simpa using h2.symm
    rw [hwin]
    change cyclicCfg hNpos 3 i (Function.update (extractWindow 3 i σ) 1
        (extractWindow 3 i σ 1 + 1)) σ = _
    rw [← update_cyclicCfg hNpos hN i (extractWindow 3 i σ) σ 1 (extractWindow 3 i σ 1 + 1),
      cyclicCfg_extractWindow hNpos hN, h1, Fin.val_one]
  exact congrFun hcfg k

/-- On a ring of \(N \ge 3\) qubits, the \(i\)-th term of the periodic cluster
interaction is the negative of the translated stabilizer \(K_i\). -/
theorem clusterRingInteraction_term_eq {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : Fin N) :
    (clusterRingInteraction N).term i = -LinearMap.toMatrix' (clusterChainStabilizer i) := by
  rw [clusterRingInteraction, ManyBody.Interaction.translationInvariant_term_of_le _ hN, map_neg,
    ManyBody.placeAlong_neg, placeAlong_clusterStabilizer_eq hN i]

/-- On a ring of \(N \ge 3\) qubits, the periodic cluster Hamiltonian is
\(-\sum_i K_i\). -/
theorem clusterHamiltonian_eq_neg_sum {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    clusterHamiltonian N = -∑ i : Fin N, LinearMap.toMatrix' (clusterChainStabilizer i) := by
  rw [clusterHamiltonian, ManyBody.Interaction.hamiltonian, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => clusterRingInteraction_term_eq hN i

/-- Bridge: on a periodic ring of \(N \ge 3\) qubits,
\(H_{\mathrm{cluster}, N} + N I = 2 H^{(3)}_{\mathrm{parent}}(A_{\mathrm{cl}})\). -/
theorem clusterHamiltonian_add_eq_parentHamiltonian {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    clusterHamiltonian N + (N : ℂ) • 1 =
      (2 : ℂ) • (parentRingInteraction clusterTensor 3 N).hamiltonian := by
  have hloc : LinearMap.toMatrix' (-clusterStabilizer) + 1 =
      (2 : ℂ) • LinearMap.toMatrix' (parentInteraction clusterTensor 3) := by
    rw [cluster_parentInteraction_three_eq, map_smul, map_sub, map_neg, LinearMap.toMatrix'_id,
      smul_smul]
    norm_num
    abel
  have hsum :
      (ManyBody.Interaction.translationInvariant (α := Fin 2) N
          (LinearMap.toMatrix' (-clusterStabilizer) + 1)).hamiltonian =
        clusterHamiltonian N + (N : ℂ) • 1 := by
    simp only [ManyBody.Interaction.hamiltonian,
      ManyBody.Interaction.translationInvariant_term_add,
      ManyBody.Interaction.translationInvariant_term_one hN, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
    rfl
  rw [← hsum, hloc, ManyBody.Interaction.hamiltonian_translationInvariant_smul]

/-- Bridge: on a periodic ring of \(N \ge 3\) qubits, the source stabilizer sum
\(H_{ZXZ, N} = -H_{\mathrm{cluster}, N} = \sum_i Z_i X_{i+1} Z_{i+2}\) of
arXiv:quant-ph/0608197, local TeX lines 374--387, satisfies
\(H_{ZXZ, N} + N I = 2 H^{(3)}_{\mathrm{parent}}(A_{\mathrm{src}})\). -/
theorem neg_clusterHamiltonian_add_eq_source_parentHamiltonian {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    -clusterHamiltonian N + (N : ℂ) • 1 =
      (2 : ℂ) • (parentRingInteraction clusterSourceTensor 3 N).hamiltonian := by
  have hloc : LinearMap.toMatrix' clusterStabilizer + 1 =
      (2 : ℂ) • LinearMap.toMatrix' (parentInteraction clusterSourceTensor 3) := by
    rw [clusterSource_parentInteraction_three_eq, map_smul, map_add, LinearMap.toMatrix'_id,
      smul_smul]
    norm_num
    abel
  have hneg : -clusterHamiltonian N =
      (ManyBody.Interaction.translationInvariant (α := Fin 2) N
        (LinearMap.toMatrix' clusterStabilizer)).hamiltonian := by
    rw [clusterHamiltonian, clusterRingInteraction, map_neg, ← neg_one_smul ℂ,
      ← ManyBody.Interaction.hamiltonian_translationInvariant_smul, smul_neg, neg_one_smul,
      neg_neg]
  have hsum :
      (ManyBody.Interaction.translationInvariant (α := Fin 2) N
          (LinearMap.toMatrix' clusterStabilizer + 1)).hamiltonian =
        -clusterHamiltonian N + (N : ℂ) • 1 := by
    rw [hneg]
    simp only [ManyBody.Interaction.hamiltonian,
      ManyBody.Interaction.translationInvariant_term_add,
      ManyBody.Interaction.translationInvariant_term_one hN, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
  rw [← hsum, hloc, ManyBody.Interaction.hamiltonian_translationInvariant_smul]

/-! ### Ground energy and unique one-dimensional ground space -/

/-- Every eigenvalue of the periodic cluster stabilizer Hamiltonian on
\(N \ge 3\) qubits is real and at least \(-N\). -/
theorem clusterHamiltonian_eigenvalue_ge {N : ℕ} [NeZero N] (hN : 3 ≤ N) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toEuclideanLin (clusterHamiltonian N)) μ) :
    μ.im = 0 ∧ -(N : ℝ) ≤ μ.re := by
  have hlin : Matrix.toLin' (clusterHamiltonian N) + (N : ℂ) • LinearMap.id =
      (2 : ℂ) • Matrix.toLin' (parentRingInteraction clusterTensor 3 N).hamiltonian := by
    rw [← Matrix.toLin'_one, ← map_smul, ← map_add,
      clusterHamiltonian_add_eq_parentHamiltonian hN, map_smul]
  have hμ' : Module.End.HasEigenvalue (Matrix.toLin' (clusterHamiltonian N)) μ := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.ofLp v) ⟨?_, by
      intro h0
      exact hv.2 ((WithLp.ofLp_injective 2) (by simpa using h0))⟩
    rw [Module.End.mem_eigenspace_iff]
    exact congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hv.1)
  have h := Complex.le_def.1 (neg_le_of_hasEigenvalue_of_add_eq_smul_parentHamiltonian
    hlin (by norm_num [Complex.le_def]) hμ')
  simp only [Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The ground space of the periodic cluster stabilizer Hamiltonian at energy
\(-N\) is the one-dimensional line spanned by the cluster state
\(\ket{V^{(N)}(A_{\mathrm{cl}})}\). -/
theorem clusterHamiltonian_groundSpace_eq {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    ManyBody.groundSpace (clusterHamiltonian N) (-(N : ℝ)) = ℂ ∙ mpvState clusterTensor N := by
  have hgs : ManyBody.groundSpace (clusterHamiltonian N) (-(N : ℝ)) =
      ManyBody.groundSpace (parentRingInteraction clusterTensor 3 N).hamiltonian 0 := by
    rw [← ManyBody.groundSpace_sub_smul_one_self (clusterHamiltonian N) (-(N : ℝ))]
    have hsub : clusterHamiltonian N - ((-(N : ℝ) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) =
        (2 : ℂ) • (parentRingInteraction clusterTensor 3 N).hamiltonian := by
      simpa [sub_neg_eq_add] using clusterHamiltonian_add_eq_parentHamiltonian hN
    rw [hsub]
    simpa using ManyBody.groundSpace_smul (c := (2 : ℝ)) (by norm_num)
      (parentRingInteraction clusterTensor 3 N).hamiltonian 0
  rw [hgs]
  exact (parentHamiltonian_unique_gs cluster_isNBlkInjective_two (by norm_num)
    (by norm_num) hN).1

/-- The ground space of the periodic cluster stabilizer Hamiltonian on
\(N \ge 3\) qubits is one-dimensional (unique ground state). -/
theorem clusterHamiltonian_groundSpace_finrank {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    Module.finrank ℂ (ManyBody.groundSpace (clusterHamiltonian N) (-(N : ℝ))) = 1 := by
  rw [clusterHamiltonian_groundSpace_eq hN]
  have hne : mpvState clusterTensor N ≠ 0 :=
    (parentHamiltonian_unique_gs cluster_isNBlkInjective_two (by norm_num) (by norm_num) hN).2
  exact finrank_span_singleton hne

/-- The ground energy \(-N\) is attained on every ring of \(N \ge 3\) qubits. -/
theorem clusterHamiltonian_hasEigenvalue_ground {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (clusterHamiltonian N)) (-(N : ℂ)) := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have hdim := clusterHamiltonian_groundSpace_finrank hN
  change Module.finrank ℂ (Module.End.eigenspace (Matrix.toEuclideanLin (clusterHamiltonian N))
    ((-(N : ℝ) : ℝ) : ℂ)) = 1 at hdim
  rw [Complex.ofReal_neg, Complex.ofReal_natCast, hbot, finrank_bot] at hdim
  omega

/-! ### Commuting stabilizers, exact spectrum, and spectral gap -/

/-- The cyclic forward shift by one site is injective on `Fin N`. -/
private lemma cyclicForwardSite_one_injective {N : ℕ} :
    Function.Injective (fun k : Fin N => cyclicForwardSite k 1) := by
  intro a b h
  have hmod : (a.val + 1) % N = (b.val + 1) % N := congrArg Fin.val h
  have ha := a.isLt
  have hb := b.isLt
  have hsub : a.val = b.val := by
    by_cases ha1 : a.val + 1 < N <;> by_cases hb1 : b.val + 1 < N
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod; omega
    · have hbN : b.val + 1 = N := by omega
      rw [Nat.mod_eq_of_lt ha1, hbN, Nat.mod_self] at hmod; omega
    · have haN : a.val + 1 = N := by omega
      rw [haN, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod; omega
    · omega
  exact Fin.ext hsub

/-- Flipping a single qubit reverses its Pauli-\(Z\) sign and leaves all other
qubits unchanged. -/
private lemma neg_one_pow_update_flip {N : ℕ} (σ : Fin N → Fin 2) (a k : Fin N) :
    (-1 : ℂ) ^ (Function.update σ a (σ a + 1) k).val =
      (-1 : ℂ) ^ (σ k).val * (if k = a then (-1 : ℂ) else 1) := by
  by_cases hka : k = a
  · subst hka
    simp only [Function.update_self, ite_true]
    generalize σ k = x
    fin_cases x <;> norm_num
  · simp [hka]

/-- All translated cluster stabilizers \(K_i = Z_i X_{i+1} Z_{i+2}\) pairwise
commute on any periodic ring. -/
theorem commute_clusterChainStabilizer {N : ℕ} (i j : Fin N) :
    Commute (clusterChainStabilizer i) (clusterChainStabilizer j) := by
  rw [Commute, SemiconjBy]
  refine LinearMap.ext fun ψ => funext fun σ => ?_
  simp only [Module.End.mul_apply, clusterChainStabilizer_apply]
  have hflip :
      Function.update (Function.update σ (cyclicForwardSite i 1)
          (σ (cyclicForwardSite i 1) + 1))
        (cyclicForwardSite j 1)
        (Function.update σ (cyclicForwardSite i 1) (σ (cyclicForwardSite i 1) + 1)
          (cyclicForwardSite j 1) + 1) =
      Function.update (Function.update σ (cyclicForwardSite j 1)
          (σ (cyclicForwardSite j 1) + 1))
        (cyclicForwardSite i 1)
        (Function.update σ (cyclicForwardSite j 1) (σ (cyclicForwardSite j 1) + 1)
          (cyclicForwardSite i 1) + 1) := by
    by_cases hij : cyclicForwardSite i 1 = cyclicForwardSite j 1
    · rw [hij]
    · rw [Function.update_of_ne (Ne.symm hij), Function.update_of_ne hij,
        Function.update_comm hij]
  rw [hflip]
  have hiff1 : j = cyclicForwardSite i 1 ↔
      cyclicForwardSite j 1 = cyclicForwardSite i 2 := by
    rw [← cyclicForwardSite_one_injective.eq_iff, cyclicForwardSite_forwardSite]
  have hiff2 : cyclicForwardSite j 2 = cyclicForwardSite i 1 ↔
      cyclicForwardSite j 1 = i := by
    constructor
    · intro h
      have h' : cyclicForwardSite (cyclicForwardSite j 1) 1 = cyclicForwardSite i 1 := by
        simpa [cyclicForwardSite_forwardSite] using h
      exact cyclicForwardSite_one_injective h'
    · intro h
      have h' := congrArg (fun k => cyclicForwardSite k 1) h
      simpa [cyclicForwardSite_forwardSite] using h'
  simp only [pow_add, neg_one_pow_update_flip]
  have hsign1 : (if j = cyclicForwardSite i 1 then (-1 : ℂ) else 1) =
      (if cyclicForwardSite i 2 = cyclicForwardSite j 1 then (-1 : ℂ) else 1) :=
    if_congr (hiff1.trans eq_comm) rfl rfl
  have hsign2 : (if cyclicForwardSite j 2 = cyclicForwardSite i 1 then (-1 : ℂ) else 1) =
      (if i = cyclicForwardSite j 1 then (-1 : ℂ) else 1) :=
    if_congr (hiff2.trans eq_comm) rfl rfl
  rw [hsign1, hsign2]
  ring

/-- On a ring of \(N \ge 3\) qubits, all local projector terms of the three-site
cluster parent Hamiltonian pairwise commute. -/
theorem commute_parentRingInteraction_term_cluster {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (i j : Fin N) :
    Commute ((parentRingInteraction clusterTensor 3 N).term i)
      ((parentRingInteraction clusterTensor 3 N).term j) := by
  have hterm (k : Fin N) : (parentRingInteraction clusterTensor 3 N).term k =
      (1 / 2 : ℂ) • (1 - LinearMap.toMatrix' (clusterChainStabilizer k)) := by
    rw [parentRingInteraction, ManyBody.Interaction.translationInvariant_term_of_le _ hN,
      cluster_parentInteraction_three_eq, map_smul, map_sub, LinearMap.toMatrix'_id,
      ManyBody.placeAlong_smul, ManyBody.placeAlong_sub, ManyBody.placeAlong_one,
      placeAlong_clusterStabilizer_eq hN k]
  have hcomm : Commute (LinearMap.toMatrix' (clusterChainStabilizer i))
      (LinearMap.toMatrix' (clusterChainStabilizer j)) := by
    rw [Commute, SemiconjBy, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    exact congrArg LinearMap.toMatrix' (commute_clusterChainStabilizer i j)
  rw [hterm i, hterm j]
  have h1 : Commute (1 - LinearMap.toMatrix' (clusterChainStabilizer i)) 1 :=
    (Commute.one_left 1).sub_left (Commute.one_right _)
  have h2 : Commute (1 - LinearMap.toMatrix' (clusterChainStabilizer i))
      (LinearMap.toMatrix' (clusterChainStabilizer j)) :=
    (Commute.one_left _).sub_left hcomm
  exact (h1.sub_right h2).smul_left _ |>.smul_right _

/-- Every eigenvalue of a finite sum of pairwise commuting idempotent operators
is a natural number bounded by the number of summands. -/
private lemma eigenvalue_sum_commuting_idempotents {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (P : ι → V →ₗ[ℂ] V) (hidem : ∀ i, P i ∘ₗ P i = P i)
    (hcomm : ∀ i j, Commute (P i) (P j)) (s : Finset ι) :
    ∀ {μ : ℂ}, Module.End.HasEigenvalue (∑ i ∈ s, P i) μ →
      ∃ k : ℕ, k ≤ s.card ∧ μ = (k : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have h0 : (0 : V) = μ • v := by
      simpa using Module.End.mem_eigenspace_iff.mp hv.1
    have hμ0 : μ = 0 := (smul_eq_zero.mp h0.symm).resolve_right hv.2
    exact ⟨0, le_rfl, by simpa using hμ0⟩
  | @insert a s ha ih =>
    intro μ hμ
    rw [Finset.sum_insert ha] at hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    set T : V →ₗ[ℂ] V := ∑ i ∈ s, P i
    have hPaT : ∀ x, P a (T x) = T (P a x) := fun x => by
      simp only [T, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hcomm a i) x
    have hPaSq : ∀ x, P a (P a x) = P a x := fun x => LinearMap.congr_fun (hidem a) x
    have hEig : P a v + T v = μ • v := by
      simpa [LinearMap.add_apply] using Module.End.mem_eigenspace_iff.mp hv.1
    by_cases hw : P a v ≠ 0
    · have hTw : T (P a v) = (μ - 1) • P a v := by
        rw [← hPaT v, eq_sub_of_add_eq' hEig, map_sub, map_smul, hPaSq v, sub_smul, one_smul]
      obtain ⟨k, hk, hkeq⟩ := ih (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hTw, hw⟩)
      refine ⟨k + 1, by rw [Finset.card_insert_of_notMem ha]; omega, ?_⟩
      push_cast
      linear_combination hkeq
    · push Not at hw
      have hTv : T v = μ • v := by simpa [hw] using hEig
      obtain ⟨k, hk, hkeq⟩ := ih (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hTv, hv.2⟩)
      exact ⟨k, by rw [Finset.card_insert_of_notMem ha]; omega, hkeq⟩

/-- Every eigenvalue of the periodic cluster stabilizer Hamiltonian on
\(N \ge 3\) qubits has the form \(-N + 2k\) for an integer \(0 \le k \le N\). -/
theorem clusterHamiltonian_eigenvalue_mem {N : ℕ} [NeZero N] (hN : 3 ≤ N) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toEuclideanLin (clusterHamiltonian N)) μ) :
    ∃ k : ℕ, k ≤ N ∧ μ = -(N : ℂ) + 2 * (k : ℂ) := by
  let P : Fin N → EuclideanSpace ℂ (Fin N → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → Fin 2) :=
    fun i => Matrix.toEuclideanLin ((parentRingInteraction clusterTensor 3 N).term i)
  have hidem : ∀ i, P i ∘ₗ P i = P i := fun i =>
    (isSymmetricProjection_toEuclideanLin_parentRingInteraction_term
      clusterTensor 3 i).isIdempotentElem.eq
  have hcomm : ∀ i j, Commute (P i) (P j) := fun i j => by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← Matrix.toEuclideanLin_mul, ← Matrix.toEuclideanLin_mul]
    exact congrArg Matrix.toEuclideanLin (commute_parentRingInteraction_term_cluster hN i j)
  have hsum : (∑ i : Fin N, P i) =
      Matrix.toEuclideanLin (parentRingInteraction clusterTensor 3 N).hamiltonian := by
    rw [ManyBody.Interaction.hamiltonian, map_sum]
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hHv : Matrix.toEuclideanLin (clusterHamiltonian N) v = μ • v :=
    Module.End.mem_eigenspace_iff.mp hv.1
  have hPv : (∑ i : Fin N, P i) v = ((μ + (N : ℂ)) / 2) • v := by
    rw [hsum]
    have hshift := congrArg (fun M => Matrix.toEuclideanLin M v)
      (clusterHamiltonian_add_eq_parentHamiltonian hN)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply, hHv] at hshift
    have h2 : (2 : ℂ) • Matrix.toEuclideanLin
        (parentRingInteraction clusterTensor 3 N).hamiltonian v = (μ + (N : ℂ)) • v := by
      rw [← hshift, add_smul]
    calc
      Matrix.toEuclideanLin (parentRingInteraction clusterTensor 3 N).hamiltonian v
          = ((1 / 2 : ℂ) * 2) • Matrix.toEuclideanLin
              (parentRingInteraction clusterTensor 3 N).hamiltonian v := by norm_num
      _ = (1 / 2 : ℂ) • ((2 : ℂ) • Matrix.toEuclideanLin
              (parentRingInteraction clusterTensor 3 N).hamiltonian v) := mul_smul _ _ _
      _ = ((μ + (N : ℂ)) / 2) • v := by rw [h2, smul_smul]; ring_nf
  obtain ⟨k, hk, hkeq⟩ := eigenvalue_sum_commuting_idempotents P hidem hcomm Finset.univ
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hPv, hv.2⟩)
  refine ⟨k, by simpa using hk, ?_⟩
  linear_combination 2 * hkeq

/-- On a periodic ring of \(N \ge 3\) qubits, the cluster stabilizer Hamiltonian
is gapped at ground energy \(-N\) with spectral gap at least \(2\). -/
theorem clusterHamiltonian_isGapped {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    ManyBody.IsGapped (clusterHamiltonian N) (-(N : ℝ)) 2 := by
  refine ⟨?_, fun μ hμ => ?_⟩
  · intro hbot
    have hdim := clusterHamiltonian_groundSpace_finrank hN
    rw [hbot, finrank_bot] at hdim
    omega
  · obtain ⟨k, _, rfl⟩ := clusterHamiltonian_eigenvalue_mem hN hμ
    rcases k.eq_zero_or_pos with rfl | hk
    · left; simp
    · right
      rw [Complex.le_def]
      refine ⟨?_, by simp⟩
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_natCast,
        Complex.ofReal_ofNat, Complex.add_re, Complex.neg_re, Complex.natCast_re,
        Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, Complex.natCast_im, mul_zero,
        sub_zero]
      linarith

/-- Acting by a single Pauli \(Z\) at site \(1\) on the periodic cluster state
flips the stabilizer eigenvalue at site \(0\) from \(+1\) to \(-1\) and leaves
all other stabilizers invariant, giving an explicit eigenvector of energy
\(-N + 2\). -/
theorem clusterHamiltonian_hasEigenvalue_firstExcited {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (clusterHamiltonian N)) (-(N : ℂ) + 2) := by
  let ψ : NSiteSpace (Fin 2) N := mpv clusterTensor
  have hψne : ψ ≠ 0 :=
    mpv_ne_zero_of_isNBlkInjective cluster_isNBlkInjective_two (by norm_num) (by omega)
  have hψstab : ∀ i : Fin N, clusterChainStabilizer i ψ = ψ := by
    have hmem : ψ ∈ ⨅ i : Fin N, Module.End.eigenspace (clusterChainStabilizer i) 1 := by
      rw [cluster_iInf_eigenspace_eq_mpvSubmodule hN]
      exact Submodule.mem_span_singleton_self ψ
    intro i
    have hi := (Submodule.mem_iInf _).mp hmem i
    simpa [Module.End.mem_eigenspace_iff] using hi
  let j₀ : Fin N := cyclicForwardSite (0 : Fin N) 1
  let w : NSiteSpace (Fin 2) N := fun σ => (-1 : ℂ) ^ (σ j₀).val * ψ σ
  have hwne : w ≠ 0 := by
    intro hw
    apply hψne
    ext σ
    exact (mul_eq_zero.mp (congrFun hw σ)).resolve_left (pow_ne_zero _ (by norm_num))
  have hKw : ∀ i : Fin N, clusterChainStabilizer i w = if i = 0 then -w else w := by
    intro i
    ext σ
    rw [clusterChainStabilizer_apply]
    change (-1 : ℂ) ^ ((σ i).val + (σ (cyclicForwardSite i 2)).val) *
        ((-1 : ℂ) ^ (Function.update σ (cyclicForwardSite i 1)
            (σ (cyclicForwardSite i 1) + 1) j₀).val *
          ψ (Function.update σ (cyclicForwardSite i 1) (σ (cyclicForwardSite i 1) + 1))) = _
    rw [neg_one_pow_update_flip]
    have hKψ := congrFun (hψstab i) σ
    rw [clusterChainStabilizer_apply] at hKψ
    have heq : j₀ = cyclicForwardSite i 1 ↔ i = 0 := by
      rw [eq_comm]
      exact cyclicForwardSite_one_injective.eq_iff
    by_cases hi : i = 0
    · simp only [hi, ite_true, heq.mpr hi, Pi.neg_apply, w]
      calc
        (-1 : ℂ) ^ ((σ 0).val + (σ (cyclicForwardSite 0 2)).val) *
            ((-1 : ℂ) ^ (σ j₀).val * (-1) *
              ψ (Function.update σ (cyclicForwardSite 0 1)
                (σ (cyclicForwardSite 0 1) + 1)))
            = -((-1 : ℂ) ^ (σ j₀).val *
                ((-1 : ℂ) ^ ((σ 0).val + (σ (cyclicForwardSite 0 2)).val) *
                  ψ (Function.update σ (cyclicForwardSite 0 1)
                    (σ (cyclicForwardSite 0 1) + 1)))) := by ring
        _ = -((-1 : ℂ) ^ (σ j₀).val * ψ σ) := by rw [← hi, hKψ]
    · simp only [hi, ite_false, show ¬ (j₀ = cyclicForwardSite i 1) from fun h => hi (heq.mp h),
        w]
      calc
        (-1 : ℂ) ^ ((σ i).val + (σ (cyclicForwardSite i 2)).val) *
            ((-1 : ℂ) ^ (σ j₀).val * 1 *
              ψ (Function.update σ (cyclicForwardSite i 1)
                (σ (cyclicForwardSite i 1) + 1)))
            = (-1 : ℂ) ^ (σ j₀).val *
                ((-1 : ℂ) ^ ((σ i).val + (σ (cyclicForwardSite i 2)).val) *
                  ψ (Function.update σ (cyclicForwardSite i 1)
                    (σ (cyclicForwardSite i 1) + 1))) := by ring
        _ = (-1 : ℂ) ^ (σ j₀).val * ψ σ := by rw [hKψ]
  have heigen : Matrix.toEuclideanLin (clusterHamiltonian N) (WithLp.toLp 2 w) =
      (-(N : ℂ) + 2) • WithLp.toLp 2 w := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, clusterHamiltonian_eq_neg_sum hN,
      Matrix.neg_mulVec, Matrix.sum_mulVec]
    have hterm (i : Fin N) :
        LinearMap.toMatrix' (clusterChainStabilizer i) *ᵥ w = if i = 0 then -w else w := by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', hKw i]
    simp_rw [hterm]
    ext σ
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : (∑ i : Fin N, (if i = 0 then -w else w) σ) =
        ∑ i : Fin N, (w σ + if i = 0 then (-2 : ℂ) * w σ else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = 0
      · simp [hi]; ring
      · simp [hi]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr heigen, fun h0 =>
      hwne (by simpa using congrArg WithLp.ofLp h0)⟩

/-- On a periodic ring of \(N \ge 3\) qubits, the exact spectral gap of the
cluster stabilizer Hamiltonian \(H_{\mathrm{cluster}, N} = -\sum_i Z_i X_{i+1} Z_{i+2}\)
above its ground energy \(-N\) is \(2\):
`ManyBody.IsGapped (clusterHamiltonian N) (-N) Δ` holds if and only if
\(\Delta \le 2\). -/
theorem clusterHamiltonian_isGapped_iff {N : ℕ} [NeZero N] (hN : 3 ≤ N) {Δ : ℝ} :
    ManyBody.IsGapped (clusterHamiltonian N) (-(N : ℝ)) Δ ↔ Δ ≤ 2 := by
  constructor
  · intro hgap
    rcases hgap.2 _ (clusterHamiltonian_hasEigenvalue_firstExcited hN) with heq | hle
    · norm_num at heq
    · have hre := (Complex.le_def.mp hle).1
      simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_natCast, Complex.add_re,
        Complex.neg_re, Complex.natCast_re, Complex.ofReal_re, Complex.re_ofNat] at hre
      linarith
  · intro hΔ
    exact (clusterHamiltonian_isGapped hN).mono hΔ

/-- On a periodic ring of \(N \ge 3\) qubits, the source stabilizer Hamiltonian
\(H_{ZXZ, N} = -H_{\mathrm{cluster}, N} = \sum_i Z_i X_{i+1} Z_{i+2}\) of
arXiv:quant-ph/0608197, local TeX lines 374--387, is unitarily conjugate to
\(H_{\mathrm{cluster}, N}\) by \((\sigma^z)^{\otimes N}\) and therefore also
has exact spectral gap \(2\) above \(-N\). -/
theorem neg_clusterHamiltonian_isGapped_iff {N : ℕ} [NeZero N] (hN : 3 ≤ N) {Δ : ℝ} :
    ManyBody.IsGapped (-clusterHamiltonian N) (-(N : ℝ)) Δ ↔ Δ ≤ 2 := by
  let p : (Fin N → Fin 2) → ℂ := fun σ => ∏ i : Fin N, (-1 : ℂ) ^ (σ i).val
  let U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := Matrix.diagonal p
  have hp_sq (σ : Fin N → Fin 2) : p σ * p σ = 1 := by
    simp only [p, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    generalize σ i = a
    fin_cases a <;> norm_num
  have hp_conj (σ : Fin N → Fin 2) : star (p σ) = p σ := by
    simp only [p, star_prod, star_pow, star_neg, star_one]
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change U * Uᴴ = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext σ τ
    by_cases hστ : σ = τ
    · subst hστ; simp [hp_conj, hp_sq]
    · simp [Matrix.diagonal_apply_ne _ hστ, Matrix.one_apply_ne hστ]
  have hp_flip (j : Fin N) (σ : Fin N → Fin 2) :
      p (Function.update σ j (σ j + 1)) = -p σ := by
    simp only [p]
    rw [Fintype.prod_eq_prod_compl_mul j, Fintype.prod_eq_prod_compl_mul j]
    have hcompl : (∏ i ∈ ({j} : Finset (Fin N))ᶜ,
        (-1 : ℂ) ^ (Function.update σ j (σ j + 1) i).val) =
        ∏ i ∈ ({j} : Finset (Fin N))ᶜ, (-1 : ℂ) ^ (σ i).val := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := by simpa using hi
      simp [hij]
    rw [hcompl, Function.update_self]
    generalize σ j = a
    fin_cases a <;> norm_num
  have hconj : U * clusterHamiltonian N * Uᴴ = -clusterHamiltonian N := by
    have hUconj : Uᴴ = U := by
      rw [Matrix.diagonal_conjTranspose]
      congr 1; funext σ; exact hp_conj σ
    rw [hUconj, clusterHamiltonian_eq_neg_sum hN, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun ψ => funext fun σ => ?_
    simp only [U, map_neg, LinearMap.neg_apply, Pi.neg_apply, Matrix.toLin'_mul,
      LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_apply, Matrix.mulVec_diagonal,
      clusterChainStabilizer_apply]
    rw [hp_flip]
    calc
      -(p σ * ((-1 : ℂ) ^ ((σ i).val + (σ (cyclicForwardSite i 2)).val) *
          (-p σ * ψ (Function.update σ (cyclicForwardSite i 1)
            (σ (cyclicForwardSite i 1) + 1)))))
          = (p σ * p σ) * ((-1 : ℂ) ^ ((σ i).val + (σ (cyclicForwardSite i 2)).val) *
              ψ (Function.update σ (cyclicForwardSite i 1)
                (σ (cyclicForwardSite i 1) + 1))) := by ring
      _ = (-1 : ℂ) ^ ((σ i).val + (σ (cyclicForwardSite i 2)).val) *
            ψ (Function.update σ (cyclicForwardSite i 1)
              (σ (cyclicForwardSite i 1) + 1)) := by rw [hp_sq, one_mul]
  rw [← hconj, ManyBody.isGapped_unitary_conj_iff hU_mem, clusterHamiltonian_isGapped_iff hN]

end MPSTensor

end
