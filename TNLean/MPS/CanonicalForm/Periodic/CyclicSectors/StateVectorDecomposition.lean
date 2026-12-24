/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Chain.Defs
public import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CornerTransition
public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.PeriodicSectorDecomposition
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.SectorLift
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.UnitalCanonicalSpectrum
import QICLean.Channel.Peripheral.Irreducible.LetterShift
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CyclicSectorDecomposition
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CyclicSectorRelation
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.Basic

/-!
# Fixed-length state-vector decomposition of a periodic MPS

This file formalizes a normalized form of the state-vector conclusion in
PGVWC07, Theorem 5. A period-\(p\) irreducible translation-invariant tensor has
cyclic projectors. Each starting projector gives a site-dependent
\(p\)-periodic chain of the same bond dimension, and the original fixed-length
coefficient is the sum of the component coefficients. If the ring length is
not divisible by \(p\), all component coefficients vanish.

The source counts the \(p\) peripheral eigenvalues of the one-block canonical
transfer operator. The maintained surface here is `IsPeriodic p A`: it records
irreducibility, left-canonical normalization, positivity of \(p\), and an exact
\(p\)-th-root peripheral spectrum. The theorem
claims only equality of fixed-length state vectors and does not identify the
underlying tensors.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 5, lines 849--880.

It also contains the following results.

* `MPSTensor.pgvwc07_unital_stateVector_decomposition`: PGVWC07 periodic decomposition from the
  printed canonical hypotheses.
-/

@[expose] public section

open MPTensor

section StateVectorDecomposition

open scoped Matrix BigOperators
open Matrix Finset

namespace MPSChainTensor

variable {d D p N : ℕ}

/-- Repeat a \(p\)-site pattern around a chain of length \(N\).

Site \(j\) uses the pattern entry represented additively by
`j.val • (1 : Fin p)`. -/
def repeatPeriodPattern [NeZero p] (B : MPSChainTensor (Fin d) (Fin D) p) (N : ℕ) :
    MPSChainTensor (Fin d) (Fin D) N :=
  fun j => B (j.val • (1 : Fin p))

@[simp]
theorem repeatPeriodPattern_apply [NeZero p]
    (B : MPSChainTensor (Fin d) (Fin D) p) (j : Fin N) :
    repeatPeriodPattern B N j = B (j.val • (1 : Fin p)) :=
  rfl

end MPSChainTensor

namespace MPSTensor

variable {d D p N : ℕ}

section Components

variable [NeZero p]

/-- The \(p\)-site projector pattern starting in cyclic sector \(u\).

Its local matrix is the PGVWC07 component
\(Q_{u+k} A^i Q_{u+k+1}\) and retains the original bond dimension \(D\). -/
def projectorComponentPattern (Q : Fin p → MatrixAlg D) (A : MPSTensor d D)
    (u : Fin p) : MPSChainTensor (Fin d) (Fin D) p :=
  fun k i => cornerLetter Q A (u + k) i

/-- Repeat one cyclic-projector component pattern around an \(N\)-site ring. -/
def projectorComponentChain (Q : Fin p → MatrixAlg D) (A : MPSTensor d D)
    (u : Fin p) (N : ℕ) : MPSChainTensor (Fin d) (Fin D) N :=
  MPSChainTensor.repeatPeriodPattern (projectorComponentPattern Q A u) N

@[simp]
theorem projectorComponentChain_apply
    (Q : Fin p → MatrixAlg D) (A : MPSTensor d D)
    (u : Fin p) (j : Fin N) (i : Fin d) :
    projectorComponentChain Q A u N j i =
      cornerLetter Q A (u + j.val • (1 : Fin p)) i :=
  rfl

/-- A nonempty projector-component chain evaluates to the corresponding cyclic
corner product. -/
private theorem projectorComponentChain_eval
    (Q : Fin p → MatrixAlg D) (A : MPSTensor d D)
    (hQproj : ∀ k, IsOrthogonalProjection (Q k))
    (u : Fin p) (σ : Fin (N + 1) → Fin d) :
    MPSChainTensor.eval (projectorComponentChain Q A u (N + 1)) σ =
      cornerProd Q A u (List.ofFn σ) := by
  induction N generalizing u with
  | zero =>
      rw [MPSChainTensor.eval_succ]
      simp [projectorComponentChain, projectorComponentPattern,
        MPSChainTensor.repeatPeriodPattern, cornerProd, cornerLetter]
  | succ n ih =>
      rw [MPSChainTensor.eval_succ, List.ofFn_succ, cornerProd_cons]
      have hzero :
          projectorComponentChain Q A u (n + 1 + 1) 0 =
            projectorComponentPattern Q A u 0 := by
        rfl
      have htail :
          (fun k : Fin (n + 1) =>
            projectorComponentChain Q A u (n + 1 + 1) k.succ) =
              projectorComponentChain Q A (u + 1) (n + 1) := by
        funext k i
        simp only [projectorComponentChain_apply]
        congr 1
        simp only [Fin.val_succ, add_nsmul, one_smul]
        abel
      rw [hzero, htail, ih (u + 1) (fun k => σ k.succ)]
      simp only [projectorComponentPattern, cornerLetter, add_zero, Matrix.mul_assoc]
      rw [corner_mul_cornerProd Q A (u + 1) _ (hQproj (u + 1))]

/-- Under the cyclic shift, the corner product is simply the word product with
its starting projector inserted on the left. -/
private theorem cornerProd_eq_projector_mul_evalWord
    (Q : Fin p → MatrixAlg D) (A : MPSTensor d D)
    (hQproj : ∀ k, IsOrthogonalProjection (Q k))
    (hshift : ∀ k i, Q k * A i = A i * Q (k + 1))
    (u : Fin p) (w : List (Fin d)) :
    cornerProd Q A u w = Q u * Kraus.evalWord A w := by
  rw [cornerProd_eq_conj_evalWord Q A hQproj hshift]
  have htransport := projector_mul_evalWord_eq_evalWord_mul_projector Q A hshift u w
  calc
    Q u * Kraus.evalWord A w * Q (u + w.length • (1 : Fin p)) =
        Kraus.evalWord A w * Q (u + w.length • (1 : Fin p)) *
          Q (u + w.length • (1 : Fin p)) := by rw [htransport]
    _ = Kraus.evalWord A w * Q (u + w.length • (1 : Fin p)) := by
      rw [Matrix.mul_assoc, (hQproj _).2]
    _ = Q u * Kraus.evalWord A w := htransport.symm

/-- At positive length, the trace of the boundary-aware corner product equals the
coefficient of the corresponding explicit projector-component chain.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 5, lines 860--880. -/
theorem projectorComponentChain_coeff_eq_trace_cornerProd
    (Q : Fin p → MatrixAlg D) (A : MPSTensor d D)
    (hQproj : ∀ k, IsOrthogonalProjection (Q k))
    (u : Fin p) (σ : Fin (N + 1) → Fin d) :
    MPSChainTensor.coeff (projectorComponentChain Q A u (N + 1)) σ =
      Matrix.trace (cornerProd Q A u (List.ofFn σ)) := by
  rw [MPSChainTensor.coeff, projectorComponentChain_eval Q A hQproj]

/-- Inserting the cyclic resolution of the identity gives a boundary-aware
state-vector decomposition at every length. For
\(\sigma = (i_0, \ldots, i_{N-1})\),
\[
  \operatorname{tr}(A^{i_0}\cdots A^{i_{N-1}})
    = \sum_u \operatorname{tr}(F_u(\sigma)).
\]
Here `cornerProd` is the repeated corner-transition product starting with the
boundary projector `Q u`. At length zero, `Kraus.evalWord` gives
\(A^{[]} = 1\), while `cornerProd` gives \(F_u([]) = Q_u\), so the formula
reads \(\operatorname{tr}(1) = \sum_u \operatorname{tr}(Q_u)\). It does not
identify the empty `projectorComponentChain` coefficient, whose chain evaluation
is \(1\) and hence forgets the boundary projector.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 5, lines 860--880. The
empty-word convention is the formal extension of the source's inserted-projector
calculation. -/
theorem mpv_eq_sum_trace_cornerProd
    (Q : Fin p → MatrixAlg D) (A : MPSTensor d D)
    (hQproj : ∀ k, IsOrthogonalProjection (Q k))
    (hQsum : ∑ k, Q k = 1)
    (hshift : ∀ k i, Q k * A i = A i * Q (k + 1))
    (σ : Fin N → Fin d) :
    mpv A σ = ∑ u : Fin p, Matrix.trace (cornerProd Q A u (List.ofFn σ)) := by
  simp only [mpv, coeff, cornerProd_eq_projector_mul_evalWord Q A hQproj hshift]
  calc
    (Kraus.evalWord A (List.ofFn σ)).trace =
        ((∑ u : Fin p, Q u) * Kraus.evalWord A (List.ofFn σ)).trace := by rw [hQsum, one_mul]
    _ = ∑ u : Fin p, (Q u * Kraus.evalWord A (List.ofFn σ)).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]

/-- At every positive length, inserting the cyclic resolution of the identity
splits an MPS coefficient into the sum of the explicit projector-component
chain coefficients. -/
theorem mpv_eq_sum_projectorComponentChain_coeff
    (Q : Fin p → MatrixAlg D) (A : MPSTensor d D)
    (hQproj : ∀ k, IsOrthogonalProjection (Q k))
    (hQsum : ∑ k, Q k = 1)
    (hshift : ∀ k i, Q k * A i = A i * Q (k + 1))
    (σ : Fin (N + 1) → Fin d) :
    mpv A σ =
      ∑ u : Fin p, MPSChainTensor.coeff
        (projectorComponentChain Q A u (N + 1)) σ := by
  simp only [mpv, coeff, MPSChainTensor.coeff, projectorComponentChain_eval Q A hQproj,
    cornerProd_eq_projector_mul_evalWord Q A hQproj hshift]
  calc
    (Kraus.evalWord A (List.ofFn σ)).trace =
        ((∑ u : Fin p, Q u) * Kraus.evalWord A (List.ofFn σ)).trace := by rw [hQsum, one_mul]
    _ = ∑ u : Fin p, (Q u * Kraus.evalWord A (List.ofFn σ)).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]

/-- If the chain length does not close the cyclic sector, every component
coefficient vanishes by projector orthogonality. -/
theorem projectorComponentChain_coeff_eq_zero_of_not_dvd
    (Q : Fin p → MatrixAlg D) (A : MPSTensor d D)
    (hQproj : ∀ k, IsOrthogonalProjection (Q k))
    (hQsum : ∑ k, Q k = 1)
    (hshift : ∀ k i, Q k * A i = A i * Q (k + 1))
    {N : ℕ} (hN : ¬p ∣ N) (u : Fin p) (σ : Fin N → Fin d) :
    MPSChainTensor.coeff (projectorComponentChain Q A u N) σ = 0 := by
  have hNpos : 0 < N := by
    by_contra h
    have : N = 0 := Nat.eq_zero_of_not_pos h
    exact hN (this ▸ dvd_zero p)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNpos)
  rw [MPSChainTensor.coeff, projectorComponentChain_eval Q A hQproj,
    cornerProd_eq_conj_evalWord Q A hQproj hshift]
  have hstep : ((n + 1) • (1 : Fin p)) ≠ 0 := by
    intro hzero
    apply hN
    have hnsmul_val : ∀ t : ℕ, ((t • (1 : Fin p)) : Fin p).val = t % p := by
      intro t
      induction t with
      | zero => simp
      | succ k ih => rw [succ_nsmul, Fin.val_add, ih]; simp
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hval := congrArg Fin.val hzero
    simpa only [hnsmul_val, Fin.val_zero] using hval
  have hne : u + (n + 1) • (1 : Fin p) ≠ u := by
    intro h
    exact hstep (add_left_cancel (h.trans (add_zero u).symm))
  simp only [List.length_ofFn]
  rw [Matrix.trace_mul_cycle]
  rw [orthogonalProjection_mul_eq_zero_of_sum_eq_one Q hQproj hQsum hne, zero_mul,
    Matrix.trace_zero]

end Components

section IsPeriodic

/-- A periodic tensor supplies the inverse-reindexed cyclic projectors in the
orientation used by PGVWC07, Theorem 5:
`Q_k A^i = A^i Q_{k+1}`.

The projectors act on the original \(D\)-dimensional virtual space; no
bond-dimension compression occurs. -/
theorem exists_paper_cyclic_projectors_of_isPeriodic {α : Type*} [Fintype α]
    (A : MPTensor α (Fin D)) (hA : IsPeriodic p A) :
    let _ : NeZero p := ⟨Nat.ne_of_gt hA.period_pos⟩
    ∃ Q : Fin p → MatrixAlg D,
      (∀ k, IsOrthogonalProjection (Q k)) ∧
      (∑ k, Q k = 1) ∧
      (∀ k, Q k ≠ 0) ∧
      (∀ k i, Q k * A i = A i * Q (k + 1)) := by
  let : NeZero D := ⟨hA.bondDim_ne_zero⟩
  let : NeZero p := ⟨Nat.ne_of_gt hA.period_pos⟩
  obtain ⟨_dim, _blocks, P, _φ, _V, _hLC, _hMPV, hPproj, hPsum, hCyclic,
    _hComm, _hTrace, _hIntertwine, _hMul, _hStar, _hNondeg, _hLetter,
    _hV_iso, _hV_range, _hEmbed⟩ :=
    exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic A hA
  have hCyclic' :
      ∀ k, Kraus.mapLM (fun i => (A i)ᴴ) (P (k + 1)) = P k := by
    intro k
    simpa [cyclicNextOfPos, Fin.add_def] using hCyclic k
  let Q : Fin p → MatrixAlg D := fun k => P (-k)
  refine ⟨Q, fun k => hPproj (-k), ?_, ?_, ?_⟩
  · change (∑ k, P (-k)) = 1
    (convert (Equiv.sum_comp (Equiv.neg (Fin p)) P).trans hPsum using 1; rfl)
  · exact fun k => cyclic_projection_ne_zero_of_sum_one hPsum hCyclic' (-k)
  · intro k i
    exact negReindex_paper_shift A hA.leftCanonical hPproj hCyclic' k i

/-- Adding a number of unit shifts divisible by `p` fixes every index in `Fin p`. -/
private theorem add_nsmul_one_fin_eq_self_of_dvd [NeZero p]
    {N : ℕ} (hdiv : p ∣ N) (u : Fin p) :
    u + N • (1 : Fin p) = u := by
  obtain ⟨k, rfl⟩ := hdiv
  have hpzero : p • (1 : Fin p) = 0 := by
    simpa only [Fintype.card_fin] using
      (card_nsmul_eq_zero (x := (1 : Fin p)))
  have hcycle : (p * k) • (1 : Fin p) = 0 := by
    calc
      (p * k) • (1 : Fin p) = k • (p • (1 : Fin p)) := by
        rw [mul_comm, mul_nsmul']
      _ = k • 0 := by rw [hpzero]
      _ = 0 := nsmul_zero k
  rw [hcycle, add_zero]

/-- **PGVWC07 Theorem 5, boundary-aware periodic branch.**

If \(p\mid N\), a period-\(p\) tensor supplies cyclic projectors and a
fixed-length decomposition into the traces of its repeated corner-transition
products. This formulation is valid at every length. At \(N=0\), divisibility
and sector closure are automatic, and the decomposition uses the boundary
values `cornerProd Q A u [] = Q u`; it does not claim that the coefficients of
empty `projectorComponentChain`s retain those projectors.

The source phrases the hypothesis as a one-block canonical transfer operator
with \(p\) peripheral eigenvalues. Here `IsPeriodic p A` is the maintained
normalized surface: it states irreducibility, left-canonical form, positive
period, and peripheral spectrum equal to the \(p\)-th roots of unity.

This is the trace-preserving companion of the unital theorem
`pgvwc07_unital_stateVector_decomposition` below. The empty-word boundary
convention is recorded in `docs/paper-gaps/pgvwc07_periodic_decomposition_scope.tex`.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 5, lines 849--880. -/
theorem pgvwc07_periodic_stateVector_boundary_decomposition_of_dvd
    (A : MPSTensor d D) (hA : IsPeriodic p A)
    {N : ℕ} (hdiv : p ∣ N) :
    let _ : NeZero p := ⟨Nat.ne_of_gt hA.period_pos⟩
    ∃ Q : Fin p → MatrixAlg D,
      (∀ k, IsOrthogonalProjection (Q k)) ∧
      (∑ k, Q k = 1) ∧
      (∀ k i, Q k * A i = A i * Q (k + 1)) ∧
      (∀ (u : Fin p) (j : Fin N) (i : Fin d),
        projectorComponentChain Q A u N j i =
          Q (u + j.val • (1 : Fin p)) * A i *
            Q (u + j.val • (1 : Fin p) + 1)) ∧
      (∀ u : Fin p, u + N • (1 : Fin p) = u) ∧
      (∀ σ : Fin N → Fin d,
        mpv A σ = ∑ u : Fin p, Matrix.trace (cornerProd Q A u (List.ofFn σ))) := by
  let : NeZero p := ⟨Nat.ne_of_gt hA.period_pos⟩
  obtain ⟨Q, hQproj, hQsum, _, hshift⟩ := exists_paper_cyclic_projectors_of_isPeriodic A hA
  refine ⟨Q, hQproj, hQsum, hshift, ?_, ?_, ?_⟩
  · intro u j i
    rfl
  · exact add_nsmul_one_fin_eq_self_of_dvd hdiv
  · exact mpv_eq_sum_trace_cornerProd Q A hQproj hQsum hshift

/-- **PGVWC07 Theorem 5, periodic branch.**

If \(p\mid N\), a period-\(p\) tensor generates at length \(N\) the sum of
\(p\) explicit \(p\)-periodic component chains. Component \(u\) has local
matrices \(Q_{u+j} A^i Q_{u+j+1}\), uses the original bond dimension \(D\), and
closes its virtual sector after \(N\) sites.

The source phrases the hypothesis as a one-block canonical transfer operator
with \(p\) peripheral eigenvalues. Here `IsPeriodic p A` is the maintained
normalized surface: it states irreducibility, left-canonical form, positive
period, and peripheral spectrum equal to the \(p\)-th roots of unity.
Only the fixed-length state-vector equality is asserted.

This is the trace-preserving companion of the unital theorem
`pgvwc07_unital_stateVector_decomposition` below. The empty-word boundary
convention is recorded in `docs/paper-gaps/pgvwc07_periodic_decomposition_scope.tex`.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 5, lines 849--880. -/
theorem pgvwc07_periodic_stateVector_decomposition_of_dvd
    (A : MPSTensor d D) (hA : IsPeriodic p A)
    {N : ℕ} (hN : 0 < N) (hdiv : p ∣ N) :
    let _ : NeZero p := ⟨Nat.ne_of_gt hA.period_pos⟩
    ∃ Q : Fin p → MatrixAlg D,
      (∀ k, IsOrthogonalProjection (Q k)) ∧
      (∑ k, Q k = 1) ∧
      (∀ k i, Q k * A i = A i * Q (k + 1)) ∧
      (∀ (u : Fin p) (j : Fin N) (i : Fin d),
        projectorComponentChain Q A u N j i =
          Q (u + j.val • (1 : Fin p)) * A i *
            Q (u + j.val • (1 : Fin p) + 1)) ∧
      (∀ u : Fin p, u + N • (1 : Fin p) = u) ∧
      (∀ σ : Fin N → Fin d,
        mpv A σ = ∑ u : Fin p,
          MPSChainTensor.coeff (projectorComponentChain Q A u N) σ) := by
  let : NeZero p := ⟨Nat.ne_of_gt hA.period_pos⟩
  obtain ⟨Q, hQproj, hQsum, _, hshift⟩ := exists_paper_cyclic_projectors_of_isPeriodic A hA
  refine ⟨Q, hQproj, hQsum, hshift, ?_, ?_, ?_⟩
  · intro u j i
    rfl
  · exact add_nsmul_one_fin_eq_self_of_dvd hdiv
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    exact mpv_eq_sum_projectorComponentChain_coeff Q A hQproj hQsum hshift

/-- **PGVWC07 Theorem 5, vanishing branch.**

If the period does not divide the ring length, every cyclic-projector
component of the trace has zero contribution, and therefore the original
fixed-length state vector is zero.

This is the trace-preserving companion of the unital theorem
`pgvwc07_unital_stateVector_decomposition` below. The empty-word boundary
convention is recorded in `docs/paper-gaps/pgvwc07_periodic_decomposition_scope.tex`.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 5, lines 849--880. -/
theorem pgvwc07_stateVector_eq_zero_of_not_dvd {α : Type*} [Fintype α]
    (A : MPTensor α (Fin D)) (hA : IsPeriodic p A)
    {N : ℕ} (hN : ¬p ∣ N) :
    ∀ σ : Fin N → α, mpv A σ = 0 := by
  let : NeZero p := ⟨Nat.ne_of_gt hA.period_pos⟩
  obtain ⟨Q, hQproj, hQsum, _, hshift⟩ := exists_paper_cyclic_projectors_of_isPeriodic A hA
  have hstep : (N • (1 : Fin p)) ≠ 0 := by
    intro hzero
    apply hN
    have hnsmul_val : ∀ t : ℕ, ((t • (1 : Fin p)) : Fin p).val = t % p := by
      intro t
      induction t with
      | zero => simp
      | succ k ih => rw [succ_nsmul, Fin.val_add, ih]; simp
    apply Nat.dvd_iff_mod_eq_zero.mpr
    simpa only [hnsmul_val, Fin.val_zero] using congrArg Fin.val hzero
  intro σ
  simp only [mpv, coeff]
  rw [← one_mul (Kraus.evalWord A (List.ofFn σ)), ← hQsum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hne : u + N • (1 : Fin p) ≠ u := fun h =>
    hstep (add_left_cancel (h.trans (add_zero u).symm))
  have ht := projector_mul_evalWord_eq_evalWord_mul_projector Q A hshift u (List.ofFn σ)
  rw [List.length_ofFn] at ht
  calc (Q u * Kraus.evalWord A (List.ofFn σ)).trace
      = (Q u * (Q u * Kraus.evalWord A (List.ofFn σ))).trace := by
        rw [← Matrix.mul_assoc, (hQproj u).2]
    _ = (Q u * Kraus.evalWord A (List.ofFn σ) * Q (u + N • (1 : Fin p))).trace := by
        rw [Matrix.mul_assoc (Q u), ← ht]
    _ = (Q (u + N • (1 : Fin p)) * Q u * Kraus.evalWord A (List.ofFn σ)).trace :=
        Matrix.trace_mul_cycle _ _ _
    _ = 0 := by
        rw [orthogonalProjection_mul_eq_zero_of_sum_eq_one Q hQproj hQsum hne, zero_mul,
          Matrix.trace_zero]

end IsPeriodic

end MPSTensor

end StateVectorDecomposition

section UnitalStateVectorDecomposition

/-!
## PGVWC07 periodic decomposition from the printed canonical hypotheses

A one-block unital canonical tensor has cyclic peripheral spectrum, with the
period equal to its peripheral eigenvalue count. The corresponding orthogonal
projectors split the original state into explicit periodic component chains of
the original bond dimension. At lengths not divisible by the period, every
component and the original state vanish.

The proof uses the original unital transfer map. It neither assumes the
trace-preserving `IsPeriodic` normalization nor changes the physical state by
conjugating or reversing its coefficients. The faithful adjoint fixed matrix
may be diagonal, as in the source, but diagonality is unnecessary here.

### References

PGVWC07, arXiv:quant-ph/0608197, Theorem 5 (`Th:periodic`), lines 849–880,
with the one-block canonical conditions of Theorem 4 (`Th:TIcanonical`).
-/

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor

/-- **PGVWC07 Theorem 5 from the source hypotheses.** The unital canonical
conditions and peripheral eigenvalue count produce the explicit cyclic
projectors and the complete fixed-length periodic decomposition. Every
component has bond dimension `D` and repeats a `p`-site matrix pattern.
Non-divisible lengths give the zero vector, component by component.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 5 and its proof,
lines 849–880, with the canonical conditions of Theorem 4. -/
theorem pgvwc07_unital_stateVector_decomposition {d D : ℕ} [NeZero D]
    (A : MPSTensor d D) (hU : ∑ i, A i * (A i)ᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ) (hΛ : Λ.PosDef)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hUnique : ∀ X, Kraus.mapLM A X = X → ∃ c : ℂ, X = c • 1)
    (p : ℕ) (hp : (peripheralEigenvalues (Kraus.mapLM A)).ncard = p) :
    ∃ hpPos : 0 < p,
      let _ : NeZero p := ⟨hpPos.ne'⟩
      ∃ Q : Fin p → MatrixAlg D,
        (∀ k, IsOrthogonalProjection (Q k)) ∧
        (∑ k, Q k = 1) ∧
        (∀ k, Q k ≠ 0) ∧
        (∀ k i, Q k * A i = A i * Q (k + 1)) ∧
        (∀ (N : ℕ) (u : Fin p) (j : Fin N) (i : Fin d),
          projectorComponentChain Q A u N j i =
            Q (u + j.val • (1 : Fin p)) * A i *
              Q (u + j.val • (1 : Fin p) + 1)) ∧
        (∀ N, 0 < N → ∀ σ : Fin N → Fin d,
          mpv A σ = ∑ u : Fin p,
            MPSChainTensor.coeff (projectorComponentChain Q A u N) σ) ∧
        (∀ N, ¬p ∣ N → ∀ (u : Fin p) (σ : Fin N → Fin d),
          MPSChainTensor.coeff (projectorComponentChain Q A u N) σ = 0) ∧
        (∀ N, ¬p ∣ N → ∀ σ : Fin N → Fin d, mpv A σ = 0) := by
  obtain ⟨hpPos, γ, hγ, hper⟩ :=
    exists_peripheral_generator_of_unital_canonical A hU Λ hΛ hΛfix hUnique p hp
  let : NeZero p := ⟨hpPos.ne'⟩
  have hIrr := isIrreducible_transferMap_of_unital_canonical A hU Λ hΛ hΛfix hUnique
  obtain ⟨_, Q, _, _, _, hQproj, hQsum, _, hcyclic⟩ :=
    SchwarzMap.exists_cyclic_decomposition
      (Kraus.mapLM A) (Kraus.isPositiveMap_mapLM A)
      (by simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital A hU)
      (Kraus.mapLM_isSchwarzMap A hU) hIrr hγ hper
  have hshift : ∀ k i, Q k * A i = A i * Q (k + 1) := by
    intro k i
    exact (Kraus.kraus_mul_cyclicProj A Q hQproj hQsum hcyclic i k).symm
  have hsum : ∀ N, 0 < N → ∀ σ : Fin N → Fin d,
      mpv A σ = ∑ u : Fin p,
        MPSChainTensor.coeff (projectorComponentChain Q A u N) σ := by
    intro N hN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact mpv_eq_sum_projectorComponentChain_coeff Q A hQproj hQsum hshift
  have hzero : ∀ N, ¬p ∣ N → ∀ (u : Fin p) (σ : Fin N → Fin d),
      MPSChainTensor.coeff (projectorComponentChain Q A u N) σ = 0 := by
    intro N hN
    exact projectorComponentChain_coeff_eq_zero_of_not_dvd Q A hQproj hQsum hshift hN
  refine ⟨hpPos, Q, hQproj, hQsum,
    cyclic_projection_ne_zero_of_sum_one hQsum hcyclic, hshift, ?_, hsum, hzero, ?_⟩
  · intro N u j i
    rfl
  · intro N hN σ
    have hNpos : 0 < N := by
      by_contra h
      exact hN (Nat.eq_zero_of_not_pos h ▸ dvd_zero p)
    rw [hsum N hNpos σ]
    exact Finset.sum_eq_zero fun u _ => hzero N hN u σ

end MPSTensor

end UnitalStateVectorDecomposition
