/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Ising.IsingGauge
import TNLean.MPS.Examples.Ising.IsingFusionAlgebra

/-!
# The Ising sector letters, read off block by block

**Source.** Construction of this development. The weighted bond object `Θ_2 = 5 A_1 ⊕ 3 A_ψ`
of `IsingGauge` is block diagonal, and the letter `(h, j)` of `A_1` vanishes unless `j = h`,
while the letter `(h, j)` of `A_ψ` vanishes unless `j` is the label obtained from `h` by fusing
`ψ` into both outer labels. The Ising fusion rules entering this are those of Bultinck, Mariën,
Williamson, Sahinoglu, Haegeman and Verstraete 2017 (arXiv:1511.08090), Appendix D.2.1,
`References/1511.08090/AnyonsPEPS.tex` lines 1305–1323.

**Formalized here.** In the sector `r = ρ(h)`, every entry of the stacked letter
`Θ_2 ⋆ (√2 A_σ)` at `(h, h')` is therefore a single product: on the `P_1` block it is
`5 [A_1]_{hh} [√2 A_σ]_{hh'}`, on the `P_ψ` block it is `3 [A_ψ]_{h ψh} [√2 A_σ]_{ψh, h'}`,
and it vanishes off the two blocks. The four sector checks of the letter identity decide the
letters in this form instead of summing over the ten middle labels; the trivial (`ρ = 1`) and
fermion (`ρ = ψ`) sectors are decided here, and the two halves of the spin (`ρ = σ`) sector are
decided in `IsingWeightedTwist`.

## Main definitions

* `IsingTwist.isingPsiPartner`: the label `(ψ ⊗ x', ρ, ψ ⊗ x)` attached to `(x', ρ, x)`.
* `IsingTwist.stackBlockwise`, `IsingTwist.conjBlockwise`: the stacked letter and its conjugate
  in the block coordinates, one product per entry.

## Main results

* `IsingTwist.stackSector_eq_stackBlockwise`, `IsingTwist.conjSector_eq_conjBlockwise`: in the
  sector of the left label, the sector matrices are the blockwise ones.
* `IsingTwist.conjSector_eq_blockDiagonal_of_rho_zero`: every letter of the trivial sector is
  block diagonal with the prescribed blocks.
* `IsingTwist.conjSector_eq_blockDiagonal_of_rho_one`: every letter of the fermion sector is
  block diagonal with the prescribed blocks.

## References

- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
-/

@[expose] public section

namespace IsingTwist

open MPSTensor Zsqrtd

/-- The label `(ψ ⊗ x', ρ, ψ ⊗ x)` attached to the label `(x', ρ, x)`, with `ψ ⊗ σ = σ`: the
only label `j` for which the letter `(h, j)` of `A_ψ` can be nonzero. -/
def isingPsiPartner : Fin 10 → Fin 10 := ![3, 4, 5, 0, 1, 2, 6, 7, 9, 8]

theorem isingOneZ_eq_zero_of_ne : ∀ h j : Fin 10, j ≠ h → isingOneZ (h, j) = 0 :=
  fun h j hj => by rw [isingOneZ_eq_smul_single, ite_eq_right hj, zero_smul]

theorem isingPsiZ_eq_zero_of_ne :
    ∀ h j : Fin 10, j ≠ isingPsiPartner h → isingPsiZ (h, j) = 0 :=
  fun h j hj => by
    rw [isingPsiZ_eq_smul_single, ite_eq_right (show j ≠ isingPsiFuse h from hj), zero_smul]

theorem isingRho_isingPsiPartner : ∀ h : Fin 10, isingRho (isingPsiPartner h) = isingRho h := by
  decide

/-- One entry of the stacked letter `(h, h')`, indexed by the block coordinates of `Θ_2` and the
coordinates of `P_σ`: a single product on each diagonal block of `Θ_2`, zero off them. -/
def blockwiseEntry (h h' : Fin 10) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Fin 4 → Fin 4 → ℤ√2
  | .inl i, .inl i', k, k' => 5 * isingOneZ (h, h) i i' * isingSigmaZ (h, h') k k'
  | .inr i, .inr i', k, k' =>
      3 * isingPsiZ (h, isingPsiPartner h) i i' * isingSigmaZ (isingPsiPartner h, h') k k'
  | _, _, _, _ => 0

/-- The stacked letter `(h, h')` in the bond order of `stackSector`, one product per entry. -/
def stackBlockwise (h h' : Fin 10) : Matrix (Fin 24) (Fin 24) (ℤ√2) :=
  Matrix.of fun a b =>
    let p := (finProdFinEquiv (m := 6) (n := 4)).symm a
    let q := (finProdFinEquiv (m := 6) (n := 4)).symm b
    blockwiseEntry h h' ((finSumFinEquiv (m := 3) (n := 3)).symm p.1)
      ((finSumFinEquiv (m := 3) (n := 3)).symm q.1) p.2 q.2

theorem stackSector_eq_stackBlockwise {r : Fin 3} {h : Fin 10} (hr : isingRho h = r)
    (h' : Fin 10) : stackSector r h h' = stackBlockwise h h' := by
  refine Matrix.ext fun a b => ?_
  simp only [stackSector, stackBlockwise, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.of_apply]
  generalize (finProdFinEquiv (m := 6) (n := 4)).symm a = p
  generalize (finProdFinEquiv (m := 6) (n := 4)).symm b = q
  obtain ⟨i, k⟩ := p
  obtain ⟨i', k'⟩ := q
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 3) (n := 3)).surjective i
  obtain ⟨s', rfl⟩ := (finSumFinEquiv (m := 3) (n := 3)).surjective i'
  have hterm : ∀ j : Fin 10, (if isingRho j = r then
      Matrix.kronecker (thetaTwoZ (h, j)) (isingSigmaZ (j, h')) else 0) (finSumFinEquiv s, k)
        (finSumFinEquiv s', k') = if isingRho j = r then
      Matrix.fromBlocks ((5 : ℤ√2) • isingOneZ (h, j)) 0 0 ((3 : ℤ√2) • isingPsiZ (h, j)) s s' *
        isingSigmaZ (j, h') k k' else 0 := by
    intro j
    split_ifs <;> simp [thetaTwoZ, Matrix.kronecker]
  simp only [Matrix.kronecker] at hterm
  rw [Finset.sum_congr rfl fun j _ => hterm j, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases s with i | i <;> rcases s' with i' | i'
  · rw [Finset.sum_eq_single h]
    · simp [blockwiseEntry, hr, mul_assoc]
    · intro j _ hj
      simp [isingOneZ_eq_zero_of_ne h j hj]
    · simp
  · simp [blockwiseEntry]
  · simp [blockwiseEntry]
  · rw [Finset.sum_eq_single (isingPsiPartner h)]
    · simp [blockwiseEntry, isingRho_isingPsiPartner, hr, mul_assoc]
    · intro j _ hj
      simp [isingPsiZ_eq_zero_of_ne h j hj]
    · simp

/-- The conjugated stacked letter `(h, h')` in the block coordinates, one product per entry. -/
def conjBlockwise (h h' : Fin 10) :
    Matrix (BlockSpace isingBlockDim isingSlots 16) (BlockSpace isingBlockDim isingSlots 16)
      (ℤ√2) :=
  (Matrix.of fun x y =>
    isingSign x * stackBlockwise h h' (isingPerm x) (isingPerm y) * isingSign y).submatrix
    isingTau isingTau

theorem conjSector_eq_conjBlockwise {r : Fin 3} {h : Fin 10} (hr : isingRho h = r)
    (h' : Fin 10) : conjSector r h h' = conjBlockwise h h' := by
  rw [conjSector, conjBlockwise, stackSector_eq_stackBlockwise hr]

/-! ### The letters as sums of two matrix units

Every letter of `A_1`, `A_ψ` and `√2 A_σ` is a scaled matrix unit, so a stacked letter is the sum
of one matrix unit in each diagonal block of `Θ_2`. The signed permutation of the gauge moves
matrix units to matrix units, and the letter identity becomes a comparison of two positions and
two coefficients for each pair of labels. -/

/-- The bond coordinate of the stacked product with the `Θ_2` coordinate `s` and the `P_σ`
coordinate `k`. -/
private def stackCoord (s : Fin 3 ⊕ Fin 3) (k : Fin 4) : Fin 24 :=
  finProdFinEquiv (m := 6) (n := 4) (finSumFinEquiv (m := 3) (n := 3) s, k)

private theorem stackCoord_inj {s t : Fin 3 ⊕ Fin 3} {k l : Fin 4} :
    stackCoord s k = stackCoord t l ↔ s = t ∧ k = l := by
  simp [stackCoord]

/-- The sign of the letter `(h, isingPsiPartner h)` of `A_ψ`. -/
private def psiSign (h : Fin 10) : ℤ√2 := if h = 7 then -1 else 1

private theorem stackBlockwise_eq_add (h h' : Fin 10) :
    stackBlockwise h h' =
      (5 * isingSigmaCoefZ h h') •
          Matrix.single (stackCoord (.inl (isingLeft h)) (isingSigmaRow h h'))
            (stackCoord (.inl (isingRight h)) (isingSigmaCol h h')) 1 +
        (3 * psiSign h * isingSigmaCoefZ (isingPsiPartner h) h') •
          Matrix.single
            (stackCoord (.inr (isingPsiFlip (isingLeft h))) (isingSigmaRow (isingPsiPartner h) h'))
            (stackCoord (.inr (isingPsiFlip (isingRight h)))
              (isingSigmaCol (isingPsiPartner h) h')) 1 := by
  have hψ : isingPsiZ (h, isingPsiPartner h) = psiSign h •
      Matrix.single (isingPsiFlip (isingLeft h)) (isingPsiFlip (isingRight h)) 1 :=
    (isingPsiZ_eq_smul_single h _).trans
      (by rw [ite_eq_left (show isingPsiPartner h = isingPsiFuse h from rfl)]; rfl)
  refine Matrix.ext fun a b => ?_
  obtain ⟨⟨a, k⟩, rfl⟩ := (finProdFinEquiv (m := 6) (n := 4)).surjective a
  obtain ⟨⟨b, l⟩, rfl⟩ := (finProdFinEquiv (m := 6) (n := 4)).surjective b
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 3) (n := 3)).surjective a
  obtain ⟨t, rfl⟩ := (finSumFinEquiv (m := 3) (n := 3)).surjective b
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.single_apply,
    Matrix.single_apply]
  change _ = _ • (if stackCoord _ _ = stackCoord s k ∧ stackCoord _ _ = stackCoord t l then _
      else _) + _ • (if stackCoord _ _ = stackCoord s k ∧ stackCoord _ _ = stackCoord t l then _
      else _)
  simp only [stackCoord_inj, stackBlockwise, Matrix.of_apply, Equiv.symm_apply_apply]
  rcases s with s | s <;> rcases t with t | t <;>
    simp only [blockwiseEntry, isingOneZ_eq_smul_single h h, hψ, isingSigmaZ_eq_smul_single,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, reduceCtorEq, false_and, and_false,
      ite_false, mul_zero, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq, ite_true] <;>
    split_ifs <;> simp_all [mul_assoc]

/-- The row of the gauge with its nonzero entry in a given column. -/
private def isingPermInv : Fin 24 → Fin 24 :=
  ![8, 9, 2, 10, 11, 12, 13, 3, 0, 1, 14, 15, 16, 17, 7, 18, 19, 20, 21, 6, 4, 5, 22, 23]

private theorem eq_isingPerm_iff : ∀ x u : Fin 24, u = isingPerm x ↔ isingPermInv u = x := by
  have hl : ∀ x : Fin 24, isingPermInv (isingPerm x) = x := by decide +kernel
  have hr : ∀ u : Fin 24, isingPerm (isingPermInv u) = u := by decide +kernel
  exact fun x u => ⟨fun h => h ▸ hl x, fun h => h ▸ (hr u).symm⟩

/-- The gauge moves a matrix unit to a matrix unit. -/
private theorem conj_smul_single (c : ℤ√2) (u v : Fin 24) :
    (Matrix.of fun x y => isingSign x * (c • Matrix.single u v (1 : ℤ√2)) (isingPerm x)
      (isingPerm y) * isingSign y).submatrix isingTau isingTau =
      (c * isingSign (isingPermInv u) * isingSign (isingPermInv v)) •
        Matrix.single (isingTau.symm (isingPermInv u)) (isingTau.symm (isingPermInv v)) 1 := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.single_apply,
    eq_isingPerm_iff, Equiv.symm_apply_eq, smul_eq_mul]
  split_ifs with h
  · rw [h.1, h.2]; ring
  · ring

private theorem blockDiagonal_smul_single (c : ℤ√2) (i j : Fin 4) :
    Matrix.blockDiagonal' (isingBlockZ (c • Matrix.single i j 1)) =
      (5 * c) • Matrix.single ⟨Sum.inl ⟨0, Finset.mem_univ 0⟩, i⟩
          ⟨Sum.inl ⟨0, Finset.mem_univ 0⟩, j⟩ 1 +
        (3 * c) • Matrix.single ⟨Sum.inl ⟨1, Finset.mem_univ 1⟩, i⟩
          ⟨Sum.inl ⟨1, Finset.mem_univ 1⟩, j⟩ 1 := by
  refine Matrix.ext ?_
  rintro ⟨⟨s, _⟩ | s, p⟩ ⟨⟨t, _⟩ | t, q⟩
  · fin_cases s <;> fin_cases t <;>
      simp [Matrix.blockDiagonal'_apply, isingBlockZ, isingWeightsZ, Matrix.single_apply]
  · simp [Matrix.blockDiagonal'_apply]
  · simp [Matrix.blockDiagonal'_apply]
  · simp [Matrix.blockDiagonal'_apply, isingBlockZ]

private theorem smul_single_congr {n : Type*} [DecidableEq n] {c d : ℤ√2} {u v u' v' : n}
    (h : c = d ∧ (d ≠ 0 → u = u' ∧ v = v')) :
    c • Matrix.single u v (1 : ℤ√2) = d • Matrix.single u' v' 1 := by
  obtain ⟨rfl, h⟩ := h
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_smul]
  · rw [(h hc).1, (h hc).2]

/-- **The letter identity within a sector of the middle label** (data file §1.3, check T2-G3). -/
theorem conjBlockwise_eq_blockDiagonal (h h' : Fin 10) (hρ : isingRho h' = isingRho h) :
    conjBlockwise h h' = Matrix.blockDiagonal' (isingBlockZ (isingSigmaZ (h, h'))) := by
  have hadd : ∀ A B : Matrix (Fin 24) (Fin 24) (ℤ√2),
      (Matrix.of fun x y => isingSign x * (A + B) (isingPerm x) (isingPerm y) *
        isingSign y).submatrix isingTau isingTau =
      (Matrix.of fun x y => isingSign x * A (isingPerm x) (isingPerm y) *
        isingSign y).submatrix isingTau isingTau +
      (Matrix.of fun x y => isingSign x * B (isingPerm x) (isingPerm y) *
        isingSign y).submatrix isingTau isingTau := fun A B => Matrix.ext fun x y => by
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.add_apply]
    ring
  rw [conjBlockwise, stackBlockwise_eq_add, isingSigmaZ_eq_smul_single, blockDiagonal_smul_single,
    hadd, conj_smul_single, conj_smul_single]
  refine congrArg₂ (· + ·) (smul_single_congr ?_) (smul_single_congr ?_) <;>
    revert h h' <;> decide +kernel

/-- **The letter identity on the trivial sector** (data file §1.3, check T2-G3): every letter of
the trivial sector is block diagonal with the prescribed blocks. -/
theorem conjSector_eq_blockDiagonal_of_rho_zero :
    ∀ h h' : Fin 10, isingRho h = 0 → isingRho h' = 0 →
      conjSector 0 h h' = Matrix.blockDiagonal' (isingBlockZ (isingSigmaZ (h, h'))) := by
  exact fun h h' hh hh' => (conjSector_eq_conjBlockwise hh h').trans
    (conjBlockwise_eq_blockDiagonal h h' (hh'.trans hh.symm))

/-- **The letter identity on the fermion sector** (data file §1.3, check T2-G3): every letter of
the fermion sector is block diagonal with the prescribed blocks. -/
theorem conjSector_eq_blockDiagonal_of_rho_one :
    ∀ h h' : Fin 10, isingRho h = 1 → isingRho h' = 1 →
      conjSector 1 h h' = Matrix.blockDiagonal' (isingBlockZ (isingSigmaZ (h, h'))) := by
  exact fun h h' hh hh' => (conjSector_eq_conjBlockwise hh h').trans
    (conjBlockwise_eq_blockDiagonal h h' (hh'.trans hh.symm))

end IsingTwist
