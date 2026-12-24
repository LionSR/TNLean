/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.FinSum
public import TNLean.MPS.Tensor.Chain.Defs
public import TNLean.MPS.Tensor.Words.CyclicTrace
public import TNLean.MPS.Tensor.Chain.CyclicBlockAverage
public import QICLean.Algebra.Matrix.MatrixReindex

/-!
# Fixed-length open-boundary chains with varying bond dimensions

This file records the rectangular open-boundary MPS data used in the proof of
PGVWC07, Theorem 3. The virtual cut is fixed: only the physical configuration
is translated. Rectangular site matrices are also embedded entrywise into a
square site-dependent chain (`Matrix.zeroPad`). This embedding is an algebraic factorization
used inside TNLean; it is not a separately stated result of PGVWC07. The periodic chains with
varying bond dimensions of `TNLean.MPS.Tensor.VaryingBond.VaryingBondChain` are padded in the same
way.

It also contains the following results.

* `OBCChainTensor.pgvwc07_site_independent_matrices`,
  `OBCChainTensor.exists_pgvwc07_site_independent_tensor`: site-independent matrices for a fixed
  translation-invariant state.

## References

* arXiv:quant-ph/0608197, lines 419--429 and 620--649 of
  `Papers/quant-ph_0608197/MPSarchive.tex`.

## Zero padding of rectangular products

Rectangular bond matrices are represented in a common square matrix space
by extending their entries by zero. Multiplication is preserved whenever
the intermediate bond dimension fits in that space. The same identity for
matrix-vector multiplication allows successive bond-coordinate maps to
be evaluated in the existing open-boundary chain representation.

These are the coordinate identities used in the minimal representation
step of Section 5 of
`docs/audits/2026-10-02_mpu_rank_two_circuits.tex`.
-/

@[expose] public section

section VaryingBondOBC

section

open scoped BigOperators Matrix

/-- A fixed-length open-boundary MPS chain whose virtual dimensions may vary
from bond to bond. The first and last bond spaces are one-dimensional, and all
bond dimensions are bounded by \(D\). Intermediate bond dimensions may be zero.

Source: PGVWC07, arXiv:quant-ph/0608197, lines 419--429. -/
structure OBCChainTensor (d D N : ℕ) where
  /-- The dimension of each virtual bond space. -/
  bondDim : Fin (N + 1) → ℕ
  bondDim_le : ∀ k, bondDim k ≤ D
  left_dim : bondDim 0 = 1
  right_dim : bondDim (Fin.last N) = 1
  /-- The rectangular matrix associated with a site and physical index. -/
  tensor : ∀ k : Fin N, Fin d →
    Matrix (Fin (bondDim k.castSucc)) (Fin (bondDim k.succ)) ℂ

namespace OBCChainTensor

variable {d D N : ℕ}

/-- The bond dimensions extended to `ℕ` by `1` beyond the right endpoint. -/
def bondDimNat (A : OBCChainTensor d D N) (i : ℕ) : ℕ :=
  if h : i ≤ N then A.bondDim ⟨i, Nat.lt_succ_of_le h⟩ else 1

@[simp] theorem bondDimNat_of_le (A : OBCChainTensor d D N) {i : ℕ} (hi : i ≤ N) :
    A.bondDimNat i = A.bondDim ⟨i, Nat.lt_succ_of_le hi⟩ :=
  dite_eq_left hi

@[simp] theorem bondDimNat_zero (A : OBCChainTensor d D N) :
    A.bondDimNat 0 = A.bondDim 0 :=
  bondDimNat_of_le A (Nat.zero_le N)

@[simp] theorem bondDimNat_last (A : OBCChainTensor d D N) :
    A.bondDimNat N = A.bondDim (Fin.last N) :=
  bondDimNat_of_le A le_rfl

theorem bondDimNat_le (A : OBCChainTensor d D N) {i : ℕ} (hi : i ≤ N) :
    A.bondDimNat i ≤ D := by
  rw [bondDimNat_of_le A hi]
  exact A.bondDim_le _

/-- The site matrices viewed on the `ℕ`-indexed bond spaces `Fin (A.bondDimNat i)`. -/
def siteTensor (A : OBCChainTensor d D N) (k : Fin N) (i : Fin d) :
    Matrix (Fin (A.bondDimNat k.val)) (Fin (A.bondDimNat (k.val + 1))) ℂ :=
  (A.tensor k i).submatrix
    (Fin.cast (A.bondDimNat_of_le k.isLt.le))
    (Fin.cast (A.bondDimNat_of_le k.isLt))

/-- Ordered rectangular matrix product along an open-boundary chain. -/
def eval (A : OBCChainTensor d D N) (σ : Fin N → Fin d) :
    Matrix (Fin (A.bondDim 0)) (Fin (A.bondDim (Fin.last N))) ℂ :=
  (Kraus.Chain.eval (fun _ => Fin d) (fun i => Fin (A.bondDimNat i)) A.siteTensor σ).submatrix
    (Fin.cast A.bondDimNat_zero.symm)
    (Fin.cast A.bondDimNat_last.symm)

/-- The scalar contraction of a rectangular open-boundary chain, read at the unique
endpoint virtual indices of its ordered matrix product. At length zero it equals one.

Source: PGVWC07, arXiv:quant-ph/0608197, lines 419--429. -/
def coeff (A : OBCChainTensor d D N) (σ : Fin N → Fin d) : ℂ :=
  A.eval σ ⟨0, by rw [A.left_dim]; exact Nat.one_pos⟩
    ⟨0, by rw [A.right_dim]; exact Nat.one_pos⟩

/-- The open-boundary coefficient expands as the sum over all virtual paths of the
entry products along the chain. -/
theorem coeff_eq_sum_path (A : OBCChainTensor d D N) (σ : Fin N → Fin d) :
    A.coeff σ =
      ∑ α : (k : Fin (N + 1)) → Fin (A.bondDim k),
        ∏ k : Fin N, A.tensor k (σ k) (α k.castSucc) (α k.succ) := by
  let : Subsingleton (Fin (A.bondDimNat 0)) :=
    Fin.subsingleton_iff_le_one.mpr (by rw [A.bondDimNat_zero, A.left_dim])
  let : Subsingleton (Fin (A.bondDimNat N)) :=
    Fin.subsingleton_iff_le_one.mpr (by rw [A.bondDimNat_last, A.right_dim])
  rw [coeff, eval, Matrix.submatrix_apply,
    Kraus.Chain.eval_apply_unique_endpoints (fun _ => Fin d) (fun i => Fin (A.bondDimNat i))
      A.siteTensor σ]
  let e : ((k : Fin (N + 1)) → Fin (A.bondDimNat k.val)) ≃
      ((k : Fin (N + 1)) → Fin (A.bondDim k)) :=
    Equiv.piCongrRight fun k => finCongr (A.bondDimNat_of_le (Nat.lt_succ_iff.mp k.isLt))
  exact Fintype.sum_equiv e _ _ fun g => Finset.prod_congr rfl fun k _ => rfl

/-- Append a product-state site to an open-boundary chain.  Both the old right endpoint
and the new right endpoint are one-dimensional. -/
def snoc (A : OBCChainTensor d D N) (f : Fin d → ℂ) : OBCChainTensor d D (N + 1) where
  bondDim := Fin.snoc A.bondDim 1
  bondDim_le k := by
    refine Fin.lastCases ?_ (fun p ↦ ?_) k
    · simpa using (A.left_dim ▸ A.bondDim_le 0)
    · simpa using A.bondDim_le p
  left_dim := by simpa using A.left_dim
  right_dim := by simp
  tensor k s := by
    refine Fin.lastCases ?_ (fun p ↦ ?_) k
    · exact Matrix.reindex
        (finCongr (by simp [A.right_dim]))
        (finCongr (by simp))
        (fun _ _ ↦ f s : Matrix (Fin 1) (Fin 1) ℂ)
    · exact Matrix.reindex
        (finCongr (by simp))
        (finCongr (by
          have hp : p.castSucc.succ = p.succ.castSucc := by ext; rfl
          rw [hp]
          exact (@Fin.snoc_castSucc (N + 1) (fun _ ↦ Nat) 1 A.bondDim p.succ).symm))
        (A.tensor p s)

/-- Cyclic translation of the physical configuration. The bond-dimension
vector and the distinguished open cut are unchanged. -/
def cyclicTranslateConfig (s : Fin N) (σ : Fin N → Fin d) : Fin N → Fin d :=
  fun k => σ (k + s)

/-- Translation invariance of the state represented by one fixed-length
open-boundary chain. -/
def IsTranslationInvariantState (A : OBCChainTensor d D N) : Prop :=
  ∀ s : Fin N, ∀ σ : Fin N → Fin d,
    coeff A (cyclicTranslateConfig s σ) = coeff A σ

/-- Entrywise zero-padding of every rectangular site matrix into a \(D \times D\)
matrix (`Matrix.zeroPad`). The result is a closed square site-dependent chain, not itself the
source open-boundary representation. -/
def zeroPad (A : OBCChainTensor d D N) : MPSChainTensor (Fin d) (Fin D) N :=
  fun k i => Matrix.zeroPad D (A.tensor k i)

/-- The coefficient of a length-zero open chain is one. -/
@[simp] theorem coeff_zero (A : OBCChainTensor d D 0) (σ : Fin 0 → Fin d) :
    coeff A σ = 1 := by
  simp [coeff, eval]

/-- At length zero, the square-chain coefficient is the trace of the \(D \times D\)
identity matrix. This records the mismatch with `coeff_zero` explicitly. -/
theorem coeff_zeroPad_zero (A : OBCChainTensor d D 0)
    (σ : Fin 0 → Fin d) :
    (zeroPad A).coeff σ = D := by
  simp [MPSChainTensor.coeff, Matrix.trace_one]

/-- If one virtual bond has dimension zero, the dependent path space is empty
and the open-boundary coefficient vanishes. -/
theorem coeff_eq_zero_of_bondDim_eq_zero (A : OBCChainTensor d D N)
    (σ : Fin N → Fin d) (k : Fin (N + 1)) (hk : A.bondDim k = 0) :
    coeff A σ = 0 := by
  rw [coeff_eq_sum_path]
  let : IsEmpty ((j : Fin (N + 1)) → Fin (A.bondDim j)) :=
    ⟨fun α => Fin.elim0 (hk ▸ α k)⟩
  simp

/-- The open chain whose matrices at the site `q` are multiplied by `c`, all other site
matrices and all bond dimensions being unchanged. -/
def smulSite (A : OBCChainTensor d D N) (q : Fin N) (c : ℂ) : OBCChainTensor d D N where
  bondDim := A.bondDim
  bondDim_le := A.bondDim_le
  left_dim := A.left_dim
  right_dim := A.right_dim
  tensor p i := if p = q then c • A.tensor p i else A.tensor p i

/-- Scaling the matrices of one site multiplies every coefficient by the same scalar, since the
coefficient is a product over the sites. -/
theorem coeff_smulSite (A : OBCChainTensor d D N) (q : Fin N) (c : ℂ) :
    (A.smulSite q c).coeff = c • A.coeff := by
  classical
  funext σ
  have hsite : (A.smulSite q c).siteTensor =
      fun k i => (if k = q then c else 1) • A.siteTensor k i := by
    funext k i
    ext a b
    by_cases hk : k = q
    · simp [siteTensor, smulSite, hk]; rfl
    · simp [siteTensor, smulSite, hk]; rfl
  have hprod : (∏ k : Fin N, if k = q then c else 1) = c := by
    simp [Finset.prod_ite_eq']
  simp only [coeff, eval, Pi.smul_apply, smul_eq_mul, Matrix.submatrix_apply]
  change Kraus.Chain.eval (fun _ => Fin d) (fun i => Fin (A.bondDimNat i))
      (A.smulSite q c).siteTensor σ _ _ = _
  rw [hsite, Kraus.Chain.eval_smul, hprod]
  rfl

end OBCChainTensor

namespace MPSChainTensor

/-- The coefficient of a positive-length square site-dependent chain is the
sum of its matrix entries over cyclic virtual paths. -/
theorem coeff_eq_sum_cyclic {α β : Type*} [Fintype β] [DecidableEq β] {N : ℕ}
    (A : MPSChainTensor α β N) [NeZero N] (σ : Fin N → α) :
    A.coeff σ = ∑ g : Fin N → β,
      ∏ k : Fin N, A k (σ k) (g k) (g (k + 1)) :=
  Kraus.Chain.trace_eval_constBond_eq_sum_cyclic (fun _ => α) A σ

/-- Cyclically shifting the tensors in a square closed chain is equivalent,
at the level of coefficients, to shifting the physical configuration in the
opposite direction.

Source: arXiv:1804.04964, Applications section, lines 1807--1827 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem coeff_cyclicShift {α β : Type*} [Fintype β] [DecidableEq β] {N : ℕ}
    (A : MPSChainTensor α β N) [NeZero N]
    (σ : Fin N → α) :
    coeff (cyclicShift A) σ = coeff A (fun v => σ ((finRotate N).symm v)) := by
  rw [coeff_eq_sum_cyclic, coeff_eq_sum_cyclic]
  let e : (Fin N → β) ≃ (Fin N → β) :=
    Equiv.arrowCongr (finRotate N) (Equiv.refl β)
  refine Fintype.sum_equiv e _ _ fun g => ?_
  let F : Fin N → ℂ := fun m =>
    A m (σ ((finRotate N).symm m)) ((e g) m) ((e g) (m + 1))
  calc
    (∏ v : Fin N, (cyclicShift A) v (σ v) (g v) (g (v + 1))) =
        ∏ v : Fin N, F (finRotate N v) := by
          apply Finset.prod_congr rfl
          intro v _
          simp [F, e, cyclicShift, cyclicSucc, finRotate_apply]
    _ = ∏ m : Fin N, F m := Equiv.prod_comp (finRotate N) F

end MPSChainTensor

namespace OBCChainTensor

variable {d D N : ℕ}

private theorem chain_eval_submatrix_eq {n : ℕ} {b₁ b₂ : ℕ → ℕ}
    (hb : ∀ i ≤ n, b₁ i = b₂ i)
    (A₁ : ∀ k : Fin n, Fin d → Matrix (Fin (b₁ k.val)) (Fin (b₁ (k.val + 1))) ℂ)
    (A₂ : ∀ k : Fin n, Fin d → Matrix (Fin (b₂ k.val)) (Fin (b₂ (k.val + 1))) ℂ)
    (hA : ∀ (k : Fin n) (s : Fin d),
      A₁ k s = (A₂ k s).submatrix (Fin.cast (hb k.val k.isLt.le))
        (Fin.cast (hb (k.val + 1) k.isLt)))
    (σ : Fin n → Fin d) :
    Kraus.Chain.eval (fun _ => Fin d) (fun i => Fin (b₁ i)) A₁ σ =
      (Kraus.Chain.eval (fun _ => Fin d) (fun i => Fin (b₂ i)) A₂ σ).submatrix
        (Fin.cast (hb 0 (Nat.zero_le n))) (Fin.cast (hb n le_rfl)) := by
  induction n generalizing b₁ b₂ with
  | zero =>
    ext x y
    simp [Kraus.Chain.eval_zero, Matrix.one_apply, Fin.ext_iff]
  | succ n ih =>
    rw [Kraus.Chain.eval_succ, Kraus.Chain.eval_succ,
      hA ⟨0, Nat.succ_pos n⟩ (σ ⟨0, Nat.succ_pos n⟩),
      ih (fun i hi => hb (i + 1) (by omega)) _ _
        (fun k s => hA k.succ s) (fun k => σ k.succ)]
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact (finCongr (hb 1 (by omega))).sum_comp fun z =>
      A₂ ⟨0, Nat.succ_pos n⟩ (σ ⟨0, Nat.succ_pos n⟩) (Fin.cast (hb 0 (Nat.zero_le _)) x) z *
        Kraus.Chain.eval (fun _ => Fin d) (fun i => Fin (b₂ (i + 1)))
          (fun i => A₂ i.succ) (fun i => σ i.succ) z (Fin.cast (hb (n + 1) le_rfl) y)

/-- Appending a product-state site multiplies the old coefficient by its one-site
coefficient. -/
theorem coeff_snoc (A : OBCChainTensor d D N) (f : Fin d → ℂ)
    (σ : Fin (N + 1) → Fin d) :
    (A.snoc f).coeff σ = A.coeff (Fin.init σ) * f (σ (Fin.last N)) := by
  have hb : ∀ i ≤ N, (A.snoc f).bondDimNat i = A.bondDimNat i := fun i hi => by
    rw [bondDimNat_of_le (A.snoc f) (by omega), bondDimNat_of_le A hi]
    exact Fin.snoc_castSucc (α := fun _ => ℕ) 1 A.bondDim ⟨i, Nat.lt_succ_of_le hi⟩
  have hsite : ∀ (k : Fin N) (s : Fin d),
      (A.snoc f).siteTensor k.castSucc s =
        (A.siteTensor k s).submatrix
          (Fin.cast (hb k.val k.isLt.le)) (Fin.cast (hb (k.val + 1) k.isLt)) := by
    intro k s
    ext a b
    simp [siteTensor, snoc, Matrix.reindex_apply]
    rfl
  let : Unique (Fin ((A.snoc f).bondDimNat N)) :=
    Equiv.unique (finCongr (by rw [hb N le_rfl, A.bondDimNat_last, A.right_dim]))
  rw [coeff, eval, Matrix.submatrix_apply, Kraus.Chain.eval_succ', Matrix.mul_apply,
    Fintype.sum_unique]
  have hlast : ∀ x y, (A.snoc f).siteTensor ⟨N, Nat.lt_succ_self N⟩ (σ ⟨N, Nat.lt_succ_self N⟩)
      x y = f (σ (Fin.last N)) := fun x y => by
    change (A.snoc f).siteTensor (Fin.last N) (σ (Fin.last N)) x y = _
    simp [siteTensor, snoc, Matrix.reindex_apply]
    rfl
  rw [hlast]
  congr 1
  rw [chain_eval_submatrix_eq hb _ A.siteTensor hsite (fun k => σ k.castSucc),
    Matrix.submatrix_apply]
  let : Subsingleton (Fin (A.bondDimNat 0)) :=
    Fin.subsingleton_iff_le_one.mpr (by rw [A.bondDimNat_zero, A.left_dim])
  let : Subsingleton (Fin (A.bondDimNat N)) :=
    Fin.subsingleton_iff_le_one.mpr (by rw [A.bondDimNat_last, A.right_dim])
  rw [coeff, eval, Matrix.submatrix_apply]
  congr 1

/-- For positive length, entrywise square padding preserves every state
coefficient. Zero intermediate bond dimensions are allowed: then the dependent
path space is empty and the padded cyclic sum also vanishes.

The positive-length hypothesis is necessary. At \(N = 0\), the open-chain
coefficient is one, whereas the coefficient of the empty square chain is \(D\).

The rectangular data are from PGVWC07, arXiv:quant-ph/0608197, lines 419--429;
the zero-padding identity is TNLean's algebraic factorization. -/
theorem coeff_zeroPad (A : OBCChainTensor d D N) [NeZero N]
    (σ : Fin N → Fin d) :
    (zeroPad A).coeff σ = coeff A σ := by
  have hpad : (fun k i => Matrix.zeroPad D (A.siteTensor k i)) = zeroPad A := by
    funext k i a b
    simp only [siteTensor, zeroPad, Matrix.zeroPad, Matrix.submatrix_apply,
      A.bondDimNat_of_le k.isLt.le, A.bondDimNat_of_le k.isLt]
    change (if hα : a.val < A.bondDim k.castSucc then
        if hβ : b.val < A.bondDim k.succ then
          A.tensor k i (Fin.cast rfl ⟨a.val, hα⟩) (Fin.cast rfl ⟨b.val, hβ⟩) else 0 else 0) = _
    split_ifs <;> rfl
  rw [MPSChainTensor.coeff_eq, MPSChainTensor.eval, ← hpad,
    ← Kraus.Chain.zeroPad_eval (fun _ => Fin d) A.bondDimNat A.siteTensor σ
      (fun i hi => A.bondDimNat_le hi) (NeZero.pos N)]
  have hD : 0 < D := by
    have := A.bondDim_le 0
    rw [A.left_dim] at this
    omega
  have h0 : A.bondDimNat 0 = 1 := by rw [A.bondDimNat_zero, A.left_dim]
  have hN : A.bondDimNat N = 1 := by rw [A.bondDimNat_last, A.right_dim]
  rw [Matrix.trace, Finset.sum_eq_single ⟨0, hD⟩]
  · simp only [Matrix.diag_apply, Matrix.zeroPad, h0, hN, Nat.zero_lt_one, dite_true,
      coeff, eval, Matrix.submatrix_apply]
    rfl
  · intro x _ hx
    simp only [Matrix.diag_apply, Matrix.zeroPad, h0, hN]
    rw [dite_eq_right]
    intro hlt
    exact hx (Fin.ext (Nat.lt_one_iff.mp hlt))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A zero-dimensional virtual bond also makes the positive-length padded
square-chain coefficient vanish. -/
theorem coeff_zeroPad_eq_zero_of_bondDim_eq_zero
    (A : OBCChainTensor d D N) [NeZero N] (σ : Fin N → Fin d)
    (k : Fin (N + 1)) (hk : A.bondDim k = 0) :
    (zeroPad A).coeff σ = 0 := by
  rw [coeff_zeroPad, coeff_eq_zero_of_bondDim_eq_zero A σ k hk]

end OBCChainTensor

end

end VaryingBondOBC

section SiteIndependent

/-!
## Site-independent matrices for a fixed translation-invariant state

This file completes the construction in PGVWC07, Theorem 3. A varying-bond
open-boundary representation of a translation-invariant state on one positive
ring is first padded to a square site-dependent chain. Cyclic block averaging
then gives one site-independent tensor of bond dimension \(ND\) with the same
coefficient at that ring length.

The constructed tensor depends on \(N\). No equality at other lengths is
asserted.

Source: PGVWC07, arXiv:quant-ph/0608197, lines 620--649.
-/

open scoped BigOperators Matrix

namespace OBCChainTensor

variable {d D N : ℕ}

/-- Rotating the padded square chain by \(k\) sites is the same as translating
the physical configuration by \(-k\) in the original open-boundary
coefficient. The inverse is forced by restoring the rotated matrix product to
the distinguished open cut. -/
private theorem coeff_cyclicRotation_zeroPad_eq_coeff_cyclicTranslateConfig_neg
    (A : OBCChainTensor d D N) [NeZero N]
    (k : Fin N) (σ : Fin N → Fin d) :
    MPSChainTensor.coeff
        (MPSChainTensor.cyclicRotation A.zeroPad k) σ =
      A.coeff (cyclicTranslateConfig (-k) σ) := by
  classical
  rw [← A.coeff_zeroPad (cyclicTranslateConfig (-k) σ)]
  rw [MPSChainTensor.coeff_eq_sum_cyclic,
    MPSChainTensor.coeff_eq_sum_cyclic]
  let e : (Fin N → Fin D) ≃ (Fin N → Fin D) :=
    (finCycle k).arrowCongr (Equiv.refl (Fin D))
  refine Fintype.sum_equiv e _ _ fun g => ?_
  let F : Fin N → ℂ := fun m =>
    A.zeroPad m ((cyclicTranslateConfig (-k) σ) m)
      ((e g) m) ((e g) (m + 1))
  calc
    (∏ j : Fin N,
        (MPSChainTensor.cyclicRotation A.zeroPad k) j
          (σ j) (g j) (g (j + 1))) =
      ∏ j : Fin N, F (finCycle k j) := by
        apply Finset.prod_congr rfl
        intro j _
        simp [F, e, MPSChainTensor.cyclicRotation_apply,
          cyclicTranslateConfig, finCycle, add_assoc]
        congr 4
        abel
    _ = ∏ m : Fin N, F m := Equiv.prod_comp (finCycle k) F

/-- **Conditional PGVWC07 Theorem 3 construction.** A supplied varying-bond
open-boundary representation of a translation-invariant state on one positive
ring of length \(N\) yields a
site-independent trace-MPS representation of bond dimension \(ND\) at that
same length.

The tensor is `MPSChainTensor.cyclicBlockTensor A.zeroPad` and depends on
\(N\). Purity is used upstream in PGVWC07 to supply the rectangular open-boundary
representation; the finite cyclic-block calculation itself needs only the OBC
chain tensor and the stated translation invariance.

**Scope restriction (supplied OBC representation):** the arbitrary-state OBC
existence input of PGVWC07 Theorem 3 is not included. This boundary is recorded
in `docs/paper-gaps/pgvwc07_site_independent_scope.tex`. -/
theorem pgvwc07_site_independent_matrices
    (A : OBCChainTensor d D N) [NeZero N]
    (hTI : A.IsTranslationInvariantState) (σ : Fin N → Fin d) :
    MPTensor.mpv (MPSChainTensor.cyclicBlockTensor A.zeroPad) σ =
      A.coeff σ := by
  rw [MPSChainTensor.mpv_cyclicBlockTensor_eq_average]
  simp_rw [coeff_cyclicRotation_zeroPad_eq_coeff_cyclicTranslateConfig_neg A]
  have hTI' (k : Fin N) :
      A.coeff (cyclicTranslateConfig (-k) σ) = A.coeff σ :=
    hTI (-k) σ
  simp_rw [hTI']
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hN : (N : ℂ) ≠ 0 := by
    exact_mod_cast NeZero.ne N
  simp [hN]

/-- Existence form of `pgvwc07_site_independent_matrices`. -/
theorem exists_pgvwc07_site_independent_tensor
    (A : OBCChainTensor d D N) [NeZero N]
    (hTI : A.IsTranslationInvariantState) :
    ∃ B : MPSTensor d (N * D),
      ∀ σ : Fin N → Fin d, MPTensor.mpv B σ = A.coeff σ :=
  ⟨MPSChainTensor.cyclicBlockTensor A.zeroPad,
    pgvwc07_site_independent_matrices A hTI⟩

end OBCChainTensor

end SiteIndependent
