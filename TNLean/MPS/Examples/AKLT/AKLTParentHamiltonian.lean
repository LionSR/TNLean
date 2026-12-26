/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.AKLT.AKLT
public import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace
public import TNLean.MPS.Tensor.Overlap
import QICLean.Algebra.Combinatorics.TupleEquiv
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Tensor.GroundSpace.UniqueGroundState

/-!
# AKLT two-site parent Hamiltonian

The AKLT tensor becomes injective only after blocking two sites, so the general
uniqueness theorem for parent Hamiltonians of normal tensors covers the
three-site parent Hamiltonian and larger. The review remarks that this
locality bound is not tight: the two-site parent Hamiltonian already has a
unique ground state, which "can be seen e.g. by checking by hand that
\(\mathcal G_{1,2}\cap\mathcal G_{2,3}=\mathcal G_{1,2,3}\)"
(arXiv:2011.12127, line 2095).

This file carries out that hand check. The tensor is the one of the AKLT
example module,
\(A^0 = c\,\sigma^z\), \(A^1 = b\,\sigma^+\), \(A^2 = -b\,\sigma^-\),
\(c = 1/\sqrt3\), \(b = \sqrt2/\sqrt3\). It is the review's Pauli form
\(A^{-}=\sigma^x/\sqrt2\), \(A^{+}=\sigma^y/\sqrt2\), \(A^{0}=\sigma^z/\sqrt2\)
of lines 2390--2392, rescaled by \(\sqrt{2/3}\) and read in the physical basis
that pairs the two Pauli matrices into \(\sigma^{\pm}\):
\[
  A^0=\sqrt{\tfrac23}\,\frac{\sigma^z}{\sqrt2},\qquad
  A^1=\sqrt{\tfrac23}\,\frac{A^{-}+iA^{+}}{\sqrt2},\qquad
  A^2=-\sqrt{\tfrac23}\,\frac{A^{-}-iA^{+}}{\sqrt2}.
\]
The two-site local ground space is
\[
  \mathcal G_2(A) = \{v : v_{11} = v_{22} = 0,\ v_{01} + v_{10} = 0,\
    v_{02} + v_{20} = 0,\ 2 v_{00} + v_{12} + v_{21} = 0\},
\]
the four-dimensional space spanned by the spin-\(0\) and spin-\(1\) vectors of
two spin-\(1\) particles. A three-site vector whose two restrictions lie in
\(\mathcal G_2(A)\) is then shown, coordinate by coordinate, to be
\(\Gamma_3(X)\) for an explicit boundary matrix \(X\) read off from four of its
coefficients. The periodic two-site parent Hamiltonian on \(N \ge 3\) sites
therefore has the same ground space as the three-site one, which the general
theorem identifies with the span of the AKLT state.

## Main results

* The two-site local ground space is cut out by the five linear constraints
  above.
* The intersection property
  \((\mathcal G_{1,2}\otimes\mathcal H_3)\cap(\mathcal H_1\otimes\mathcal G_{2,3})
  = \mathcal G_{1,2,3}\) of arXiv:2011.12127, line 2095.
* The periodic two-site parent Hamiltonian on \(N\ge3\) sites has the AKLT
  state as its unique ground state.

## References

* Cirac--Pérez-García--Schuch--Verstraete 2021, arXiv:2011.12127, line 2095
  (the remark) and lines 2390--2392 (the Pauli form of the tensor, which the
  tensor used here reproduces up to the overall factor \(\sqrt{2/3}\) and a
  unitary change of the physical basis).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor

/-! ### The local ground spaces of the tensors with the pattern of the AKLT tensor -/

variable {a d b c : ℂ}

/-- The two-site local ground space of the tensor \(A^0 = \operatorname{diag}(a, d)\),
\(A^1 = b\ketbra01\), \(A^2 = c\ketbra10\) is cut out by five linear constraints: \(\Gamma_2(X)\)
has the coordinates \(a^2X_{00}+d^2X_{11}\) at \(00\), \(abX_{10}\) and \(dbX_{10}\) at \(01\) and
\(10\), \(dcX_{01}\) and \(acX_{01}\) at \(02\) and \(20\), \(bcX_{00}\) at \(12\),
\(bcX_{11}\) at \(21\), and \(0\) at \(11\) and \(22\). -/
theorem mem_groundSpace_two_akltFamilyTensor_iff (ha : a ≠ 0) (hd : d ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (v : NSiteSpace (Fin 3) 2) :
    v ∈ groundSpace (akltFamilyTensor a d b c) 2 ↔
      v ![1, 1] = 0 ∧ v ![2, 2] = 0 ∧ d * v ![0, 1] = a * v ![1, 0] ∧
        a * v ![0, 2] = d * v ![2, 0] ∧
        b * c * v ![0, 0] = a ^ 2 * v ![1, 2] + d ^ 2 * v ![2, 1] := by
  have happ (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 3) :
      groundSpaceMap (akltFamilyTensor a d b c) 2 X ![i, j] = Matrix.trace
        (akltFamilyTensor a d b c i * (akltFamilyTensor a d b c j * X)) := by
    simp [groundSpaceMap_apply, List.ofFn_succ, Kraus.evalWord, Matrix.mul_assoc]
  constructor
  · rintro ⟨X, rfl⟩
    simp only [happ, akltFamilyTensor, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · rintro ⟨h11, h22, h01, h02, h00⟩
    refine ⟨!![v ![1, 2] / (b * c), v ![0, 2] / (d * c);
      v ![0, 1] / (a * b), v ![2, 1] / (b * c)], ?_⟩
    ext σ
    rw [Matrix.eq_vecCons_fin_two σ]
    generalize σ 0 = i
    generalize σ 1 = j
    fin_cases i <;> fin_cases j <;>
      simp [happ, akltFamilyTensor, Matrix.trace_fin_two, h11, h22] <;> field_simp <;> grind

/-- A three-site vector whose restrictions to sites \(\{1,2\}\) and \(\{2,3\}\) lie in the two-site
local ground space lies in the three-site one. The boundary matrix is read off from the
coefficients at \(102\), \(002\), \(001\) and \(210\). -/
theorem mem_groundSpace_three_akltFamilyTensor (ha : a ≠ 0) (hd : d ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {ψ : NSiteSpace (Fin 3) 3} (hLeft : InLeftGround (akltFamilyTensor a d b c) 2 ψ)
    (hRight : InRightGround (akltFamilyTensor a d b c) 2 ψ) :
    ψ ∈ groundSpace (akltFamilyTensor a d b c) 3 := by
  have hsnoc (i j k : Fin 3) : (Fin.snoc ![i, j] k : Fin 3 → Fin 3) = ![i, j, k] := by
    ext l; fin_cases l <;> rfl
  have hR := fun i ↦ (mem_groundSpace_two_akltFamilyTensor_iff ha hd hb hc _).1 (hRight i)
  have hL := fun k ↦ (mem_groundSpace_two_akltFamilyTensor_iff ha hd hb hc _).1 (hLeft k)
  simp only [restrictLast_apply, hsnoc] at hL
  change ∀ i, ψ ![i, 1, 1] = 0 ∧ ψ ![i, 2, 2] = 0 ∧ d * ψ ![i, 0, 1] = a * ψ ![i, 1, 0] ∧
    a * ψ ![i, 0, 2] = d * ψ ![i, 2, 0] ∧
    b * c * ψ ![i, 0, 0] = a ^ 2 * ψ ![i, 1, 2] + d ^ 2 * ψ ![i, 2, 1] at hR
  have happ (X : Matrix (Fin 2) (Fin 2) ℂ) (i j k : Fin 3) :
      groundSpaceMap (akltFamilyTensor a d b c) 3 X ![i, j, k] = Matrix.trace
        (akltFamilyTensor a d b c i * (akltFamilyTensor a d b c j *
          (akltFamilyTensor a d b c k * X))) := by
    simp [groundSpaceMap_apply, List.ofFn_succ, Kraus.evalWord, Matrix.mul_assoc]
  have hR0 := hR 0
  have hR1 := hR 1
  have hR2 := hR 2
  have hL0 := hL 0
  have hL1 := hL 1
  have hL2 := hL 2
  clear hR hL hLeft hRight
  refine ⟨!![ψ ![1, 0, 2] / (b * d * c), ψ ![0, 0, 2] / (d ^ 2 * c);
    ψ ![0, 0, 1] / (a ^ 2 * b), ψ ![2, 1, 0] / (c * b * d)], ?_⟩
  ext σ
  rw [Matrix.eq_vecCons_fin_three σ]
  generalize σ 0 = i
  generalize σ 1 = j
  generalize σ 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [happ, akltFamilyTensor, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero,
      add_zero, zero_add] <;> (try field_simp) <;> grind
/-! ### The AKLT tensor -/

/-- The two-site local ground space of the AKLT tensor is cut out by five linear constraints.
This is the hand computation behind arXiv:2011.12127, line 2095. -/
theorem mem_aklt_groundSpace_two_iff (v : NSiteSpace (Fin 3) 2) :
    v ∈ groundSpace akltTensor 2 ↔
      v ![1, 1] = 0 ∧ v ![2, 2] = 0 ∧ v ![0, 1] + v ![1, 0] = 0 ∧
        v ![0, 2] + v ![2, 0] = 0 ∧ 2 * v ![0, 0] + v ![1, 2] + v ![2, 1] = 0 := by
  have h3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h2 : ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h : ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 2 * ((1 / Real.sqrt 3 : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, div_pow, div_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt zero_le_three]
    norm_num
  rw [akltTensor_eq_akltFamilyTensor,
    mem_groundSpace_two_akltFamilyTensor_iff h3 (neg_ne_zero.mpr h3) h2 (neg_ne_zero.mpr h2)]
  grind

/-- **The AKLT hand check** of arXiv:2011.12127, line 2095: a three-site vector
whose restrictions to sites \(\{1,2\}\) and \(\{2,3\}\) lie in the two-site
local ground space lies in the three-site local ground space. -/
theorem aklt_mem_groundSpace_three_of_inLeftGround_of_inRightGround
    {ψ : NSiteSpace (Fin 3) 3} (hLeft : InLeftGround akltTensor 2 ψ)
    (hRight : InRightGround akltTensor 2 ψ) :
    ψ ∈ groundSpace akltTensor 3 := by
  have h3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h2 : ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [akltTensor_eq_akltFamilyTensor] at hLeft hRight ⊢
  exact mem_groundSpace_three_akltFamilyTensor h3 (neg_ne_zero.mpr h3) h2 (neg_ne_zero.mpr h2)
    hLeft hRight

/-- The intersection property
\[
  (\mathcal G_{1,2}\otimes\mathcal H_3)\cap(\mathcal H_1\otimes\mathcal G_{2,3})
  = \mathcal G_{1,2,3}
\]
for the AKLT tensor, arXiv:2011.12127, line 2095. The inclusion \(\supseteq\)
is the general restriction property of local ground spaces; the inclusion
\(\subseteq\) is the hand check above. -/
theorem aklt_groundSpace_intersection_two :
    (⨅ b : Fin 3, (groundSpace akltTensor 2).comap (restrictLastₗ b)) ⊓
      (⨅ a : Fin 3, (groundSpace akltTensor 2).comap (restrictFirstₗ a)) =
      groundSpace akltTensor 3 := by
  ext ψ
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · rintro ⟨hLeft, hRight⟩
    exact aklt_mem_groundSpace_three_of_inLeftGround_of_inRightGround hLeft hRight
  · intro hψ
    exact ⟨groundSpace_inLeftGround akltTensor 2 hψ, groundSpace_inRightGround akltTensor 2 hψ⟩

/-! ### The periodic two-site parent Hamiltonian -/

/-- Every vector satisfying the cyclic two-site AKLT constraints satisfies the
cyclic three-site constraints: each cyclic three-site window restricts on
both sides to cyclic two-site windows, and the hand check of the three-site
intersection property applies. -/
theorem aklt_chainGroundSpace_two_le_chainGroundSpace_three {N : ℕ} (hN : 3 ≤ N) :
    chainGroundSpace akltTensor 2 N ≤ chainGroundSpace akltTensor 3 N := by
  have hNpos : 0 < N := by omega
  intro ψ hψ
  rw [chainGroundSpace, ite_eq_left (by omega)] at hψ
  rw [chainGroundSpace, ite_eq_left hN]
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ ⊢
  intro i τ
  apply aklt_mem_groundSpace_three_of_inLeftGround_of_inRightGround
  · intro j
    rw [cyclicRestrictₗ_restrictLast]
    exact hψ i _
  · intro j
    rw [cyclicRestrictₗ_restrictFirst hNpos hN]
    exact hψ _ _

/-- **Unique ground state of the two-site AKLT parent Hamiltonian**
(arXiv:2011.12127, line 2095). On a periodic chain of \(N\ge3\) sites, the
common kernel of the cyclic two-site AKLT constraints is spanned by the AKLT
state:
\[
  \mathcal G_{N,2}(A_{\mathrm{AKLT}}) = \mathbb C\,V^{(N)}(A_{\mathrm{AKLT}}).
\]
The two-site chain space lies in the three-site chain space by the hand
check, and the three-site chain space is the span of the AKLT state by the
general theorem for normal tensors (\(L_0 = 2 < 3\)). The finite-size
condition \(N \ge 3\) is the one under which the general theorem applies; on
two periodic sites the two-site space is \(\mathcal G_2(A)\) itself. -/
theorem aklt_chainGroundSpace_two_eq_mpvSubmodule {N : ℕ} (hN : 3 ≤ N) :
    chainGroundSpace akltTensor 2 N = mpvSubmodule akltTensor N := by
  apply le_antisymm
  · refine (aklt_chainGroundSpace_two_le_chainGroundSpace_three hN).trans ?_
    rw [chainGroundSpace_eq_mpvSubmodule_normal aklt_isNBlkInjective_two
      (by norm_num) (by norm_num) hN]
  · intro ψ hψ
    rw [mpvSubmodule, Submodule.mem_span_singleton] at hψ
    obtain ⟨a, rfl⟩ := hψ
    exact Submodule.smul_mem _ a (mpv_mem_chainGroundSpace akltTensor 2 N (by omega))

/-- The two-site AKLT parent Hamiltonian on a periodic chain of \(N\ge3\) sites
has a unique ground state, arXiv:2011.12127, line 2095: the AKLT state is nonzero and spans
the ground space at energy \(0\) of the parent Hamiltonian on the ring. -/
theorem aklt_parentHamiltonian_two_unique_gs {N : ℕ} (hN : 3 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    ManyBody.groundSpace (parentRingInteraction akltTensor 2 N).hamiltonian 0 =
        ℂ ∙ mpvState akltTensor N ∧
      mpvState akltTensor N ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨?_, mpvState_ne_zero_of_isNBlkInjective aklt_isNBlkInjective_two (by norm_num)
    (show 2 + 1 ≤ N by omega)⟩
  rw [groundSpace_hamiltonian_parentRingInteraction_eq_map_chainGroundSpace _ (by omega),
    aklt_chainGroundSpace_two_eq_mpvSubmodule hN, mpvSubmodule,
    Submodule.map_span, Set.image_singleton]
  rfl

end MPSTensor
