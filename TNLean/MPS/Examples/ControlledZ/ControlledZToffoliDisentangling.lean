/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.ControlledZ.ControlledZEdgeMPU
public import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsCharge
public import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolBlocking
import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsLSymbol
import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
import QICLean.Algebra.Kronecker.PiKroneckerProducts
import QICLean.Algebra.Word.OrderedProduct
import TNLean.MPS.Examples.AbelianPhases.AbelianGroupH2
import TNLean.MPS.Operator.Periodic.OperatorCyclicSum
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolComputation
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolSpectralReduction
import TNLean.MPS.Tensor.Words.CyclicTrace
import TNLean.MPS.Transfer.Irreducible.CommonBlockingPeriod

/-!
# Depth-1 Toffoli disentangling and blocked splitting for split-index MPS

Constructs the depth-1 commuting-gate Toffoli matrix product unitary (`toffoliMPU`) on
qubit-plus-ancilla sites `Fin 4` that disentangles `ControlledZGauging.combinedFamily`
(`∏ Z` and `∏ CZ`) into the on-site unitary `ℤ₂ × ℤ₂` action `onsiteZ2SqAction`:
* `blockKronFin`: `L`-fold Kronecker power of a physical matrix reindexed to `Fin (d ^ L)`.
* `ancEmbed`, `toffoliMPU`, `onsiteZ2SqAction`, `onsiteZ2SqBlock`: ancilla embedding
  `|x⟩ ↦ |x, 0⟩`, bond-2 Toffoli MPU, and single-site / blocked on-site actions.
* `exists_disentangled_injective_rep`: virtual projective representation and cohomology
  preservation `[ω'] = [ω]` in `H²(ℤ₂ × ℤ₂, ℂˣ)` for blocked disentangled states.
* `blockQ₀`, `blockQ₁`, `blockZ₀`, `blockΦ`, `blockTint`, `blockEdgeData`: blocked
  boundary-gate / internal-gate decomposition of `toffoliMPU` on `Fin (4 ^ L₀)`, yielding
  `block_onsite_comm_laws`, `mpo_toffoli_blockFin_mulVec`, and `block_combined_intertwine_entry`.

## References
* Stephen, arXiv:2404.15883, §6.3 (disentangling split-index MPS by a depth-1 Toffoli MPU).
* Franco Rubio–Bochniak–Cirac, arXiv:2502.20257, line 3970.
-/

@[expose] public section

noncomputable section
open ManyBody MPOTensor MPOTensor.GroupFamily MPSTensor MPTensor ScalarCohomology
open TNLean.MPS.LSymbolBlocking
open scoped BigOperators Matrix Kronecker ScalarCohomology
namespace ControlledZGauging

open TNLean.MPS.LSymbolSpectralReduction (gl_inv_mul gl_mul_inv)
/-! ### Physical Kronecker powers and basic helpers -/

/-- `L`-fold Kronecker power of a physical matrix reindexed to `Fin (d ^ L) × Fin (d₀ ^ L)`. -/
def blockKronFin {d₀ d : ℕ} (L : ℕ) (E : Matrix (Fin d) (Fin d₀) ℂ) :
    Matrix (Fin (d ^ L)) (Fin (d₀ ^ L)) ℂ :=
  (Matrix.piKronecker fun _ : Fin L ↦ E).submatrix
    (blockFinEquiv d L).symm (blockFinEquiv d₀ L).symm
/-- Blocking `rotatePhysical E A` by `L` equals `rotatePhysical (blockKronFin L E)` of the
blocked tensor. -/
theorem tensorBlockFin_rotatePhysical {d₀ d D L : ℕ} (E : Matrix (Fin d) (Fin d₀) ℂ)
    (A : MPSTensor d₀ D) :
    tensorBlockFin (rotatePhysical E A) L =
      rotatePhysical (blockKronFin L E) (tensorBlockFin A L) := funext fun i ↦ by
  simp only [tensorBlockFin, Kraus.reindexPhysical, block_rotatePhysical, rotatePhysical_apply,
    blockKronFin, Matrix.submatrix_apply]
  exact ((blockFinEquiv d₀ L).symm.sum_comp _).symm
/-- Periodic `mpv` of `rotatePhysical E A` equals `Matrix.piKronecker (fun _ ↦ E) *ᵥ mpv A`. -/
theorem mpv_rotatePhysical_eq_piKronecker_mulVec {d₀ d D : ℕ}
    (E : Matrix (Fin d) (Fin d₀) ℂ) (A : MPSTensor d₀ D) (N : ℕ) :
    (mpv (rotatePhysical E A) : (Fin N → Fin d) → ℂ) =
      Matrix.piKronecker (fun _ : Fin N ↦ E) *ᵥ mpv A := by
  funext σ; rw [mpv_rotatePhysical]
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply]
private lemma mpv_tensorBlockFin {d D N L : ℕ} (A : MPSTensor d D) (σ : Fin N → Fin (d ^ L)) :
    mpv (tensorBlockFin A L) σ =
      mpv A (Kraus.blockConfigEquiv (Fin d) N L (fun k ↦ (blockFinEquiv d L).symm (σ k))) := by
  rw [← MPSTensor.mpv_block_eq_mpv_blockConfig A L, mpv_eq, coeff_eq, mpv_eq, coeff_eq]
  congr 1; simp only [tensorBlockFin, Kraus.reindexPhysical, evalWord_ofFn_eq_prod]
private lemma invol_perm_unitary {n : ℕ} (f : Fin n → Fin n) (hf : ∀ x, f (f x) = x) :
    (Matrix.of fun i j : Fin n ↦ if i = f j then (1 : ℂ) else 0)ᴴ *
      (Matrix.of fun i j : Fin n ↦ if i = f j then (1 : ℂ) else 0) = 1 := by
  ext y z; rw [Matrix.mul_apply, Fintype.sum_eq_single (f z) fun w hw ↦ by simp [hw]]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ite_true, mul_one, Matrix.one_apply]
  have hiff : f z = f y ↔ y = z :=
    ⟨fun h ↦ by simpa [hf] using congrArg f h.symm, fun h ↦ h ▸ rfl⟩
  by_cases hyz : y = z <;> simp [hiff, hyz]
private lemma invol_perm_herm {n : ℕ} (f : Fin n → Fin n) (hf : ∀ x, f (f x) = x) :
    (Matrix.of fun i j : Fin n ↦ if i = f j then (1 : ℂ) else 0)ᴴ =
      Matrix.of fun i j : Fin n ↦ if i = f j then (1 : ℂ) else 0 := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : j = f i ↔ i = f j :=
    ⟨fun h ↦ by simpa [hf] using congrArg f h.symm,
      fun h ↦ by simpa [hf] using congrArg f h.symm⟩
  by_cases hij : i = f j
  · have h1 : _ ↔ True := iff_true_intro (hiff.mpr hij)
    have h2 : _ ↔ True := iff_true_intro hij; simp only [h1, h2, ite_true, star_one]
  · have h1 : _ ↔ False := iff_false_intro (mt hiff.mp hij)
    have h2 : _ ↔ False := iff_false_intro hij; simp only [h1, h2, ite_false, star_zero]
private lemma perm_comm_diag {n : ℕ} (f : Fin n → Fin n) (g : Fin n → ℂ)
    (hg : ∀ x, g (f x) = g x) :
    (Matrix.of fun i j : Fin n ↦ if i = f j then (1 : ℂ) else 0) * Matrix.diagonal g =
      Matrix.diagonal g * (Matrix.of fun i j : Fin n ↦ if i = f j then (1 : ℂ) else 0) := by
  ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; simp only [Matrix.of_apply]
  by_cases h : i = f j; · subst h; simp [hg]
  · simp [h]

/-- The edge data of an involution `f` of the basis that preserves the bit `p`. -/
def edgeDataOfBitPerm {n : ℕ} (p : Fin n → Fin 2) (f : Fin n → Fin n)
    (hf : ∀ x, f (f x) = x) (hp : ∀ x, p (f x) = p x) : EdgeMPUData n where
  Q₀ := Matrix.diagonal fun y ↦ if p y = 0 then 1 else 0
  Q₁ := Matrix.diagonal fun y ↦ if p y = 1 then 1 else 0
  Φ := Matrix.of fun y z ↦ if y = f z then 1 else 0
  hsum := by
    ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | hij
    · generalize p i = a; fin_cases a <;> simp
    · simp [hij]
  hQ0 := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; generalize p i = a; fin_cases a <;> simp
  hQ1 := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; generalize p i = a; fin_cases a <;> simp
  hQ01 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]; congr 1; funext i
    generalize p i = a; fin_cases a <;> simp
  hQ10 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]; congr 1; funext i
    generalize p i = a; fin_cases a <;> simp
  hQ0H := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; funext i
    dsimp only [Pi.star_apply]; generalize p i = a; fin_cases a <;> simp
  hQ1H := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; funext i
    dsimp only [Pi.star_apply]; generalize p i = a; fin_cases a <;> simp
  hΦU := by exact invol_perm_unitary f hf
  hC0 := by exact perm_comm_diag f _ fun x ↦ by simp [hp]
  hC1 := by exact perm_comm_diag f _ fun x ↦ by simp [hp]

private lemma edgeMPU_diag_perm_apply {n : ℕ} (p : Fin n → Fin 2) (f : Fin n → Fin n)
    (y z : Fin n) (l r : Fin 2) :
    edgeMPU (Matrix.diagonal fun x ↦ if p x = 0 then 1 else 0)
        (Matrix.diagonal fun x ↦ if p x = 1 then 1 else 0)
        (Matrix.of fun a b ↦ if a = f b then 1 else 0) (y, z) l r =
      if r = p z ∧ y = (if l = 0 then z else f z) then 1 else 0 := by
  rw [edgeMPU_apply]; match l, r with
  | 0, 0 => simp only [ite_true, Matrix.one_mul, Matrix.diagonal_apply]
            by_cases h1 : y = z <;> by_cases h2 : p z = 0 <;> simp [h1, h2, ne_comm]
  | 0, 1 => simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Matrix.one_mul,
              Matrix.diagonal_apply]
            by_cases h1 : y = z <;> by_cases h2 : p z = 1 <;> simp [h1, h2, ne_comm]
  | 1, 0 => simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true, Matrix.mul_diagonal,
              Matrix.of_apply]
            by_cases h1 : y = f z <;> by_cases h2 : p z = 0 <;> simp [h1, h2, ne_comm]
  | 1, 1 => simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, Matrix.mul_diagonal,
              Matrix.of_apply]
            by_cases h1 : y = f z <;> by_cases h2 : p z = 1 <;> simp [h1, h2, ne_comm]

/-! ### Depth-1 Toffoli MPU and on-site `ℤ₂ × ℤ₂` action -/

/-- The first bit of a site label in `Fin 4`. -/
def bit0 (y : Fin 4) : Fin 2 := ⟨y.val / 2, by omega⟩

/-- The second bit of a site label in `Fin 4`. -/
def bit1 (y : Fin 4) : Fin 2 := ⟨y.val % 2, by omega⟩

/-- The site label in `Fin 4` with the given two bits. -/
def mk4 (x b : Fin 2) : Fin 4 := ⟨2 * x.val + b.val, by omega⟩
private lemma bit0_mk4 (x b : Fin 2) : bit0 (mk4 x b) = x := by fin_cases x <;> fin_cases b <;> rfl
private lemma bit1_mk4 (x b : Fin 2) : bit1 (mk4 x b) = b := by fin_cases x <;> fin_cases b <;> rfl
/-- Isometric ancilla-zero embedding `|x⟩ ↦ |x, 0⟩` from `Fin 2` into `Fin 4`
(`arXiv:2404.15883`, §6.3). -/
def ancEmbed : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun y x ↦ if y = mk4 x 0 then 1 else 0
/-- The ancilla-zero embedding `ancEmbed` is isometric. -/
theorem ancEmbed_isometry : ancEmbedᴴ * ancEmbed = 1 := by
  ext x y; fin_cases x <;> fin_cases y <;> simp [ancEmbed, mk4, Matrix.mul_apply]

/-- The Toffoli step: flip the second bit of `w` when both `a` and the first bit of `w` are one. -/
def nextBit (a : Fin 2) (w : Fin 4) : Fin 4 :=
  mk4 (bit0 w) (if a = 1 ∧ bit0 w = 1 then bit1 w + 1 else bit1 w)

/-- The Toffoli step with its outer control set to one. -/
def toffoliFlip (y : Fin 4) : Fin 4 := nextBit 1 y
private lemma toffoliFlip_invol (y : Fin 4) : toffoliFlip (toffoliFlip y) = y := by
  fin_cases y <;> rfl
private lemma bit0_toffoliFlip (y : Fin 4) : bit0 (toffoliFlip y) = bit0 y := by fin_cases y <;> rfl
/-- Bundled `EdgeMPUData 4` for the single-site Toffoli MPU (`arXiv:2404.15883`, §6.3). -/
def toffoliEdgeData : EdgeMPUData 4 :=
  edgeDataOfBitPerm bit0 toffoliFlip (by exact toffoliFlip_invol) (by exact bit0_toffoliFlip)
/-- Depth-1 bond-2 commuting-gate Toffoli matrix product unitary on qubit-plus-ancilla sites
`Fin 4`, mapping `combinedFamily` to an on-site action (`arXiv:2404.15883`, §6.3). -/
def toffoliMPU : MPOTensor 4 2 := edgeMPU toffoliEdgeData.Q₀ toffoliEdgeData.Q₁ toffoliEdgeData.Φ
private lemma toffoliMPU_apply (y z : Fin 4) (l r : Fin 2) :
    toffoliMPU (y, z) l r =
      if r = bit0 z ∧ y = (if l = 0 then z else toffoliFlip z) then 1 else 0 :=
  edgeMPU_diag_perm_apply bit0 toffoliFlip y z l r

/-- The diagonal on-site action of `ℤ₂ × ℤ₂` by the signs of the two bits. -/
def onsiteZ2SqDiag (g : Multiplicative (ZMod 2 × ZMod 2)) (y : Fin 4) : ℂ :=
  (if g.toAdd.1 = 0 then 1 else zSign (bit0 y)) * (if g.toAdd.2 = 0 then 1 else zSign (bit1 y))
private lemma zSign_mul_self (a : Fin 2) : zSign a * zSign a = 1 := by fin_cases a <;> simp [zSign]
private lemma star_zSign (a : Fin 2) : star (zSign a) = zSign a := by fin_cases a <;> simp [zSign]
private lemma zSign_ite_mul (a : Fin 2) (p₁ p₂ : ZMod 2) :
    (if p₁ + p₂ = 0 then (1 : ℂ) else zSign a) =
      (if p₁ = 0 then 1 else zSign a) * (if p₂ = 0 then 1 else zSign a) := by
  have h2 (p : ZMod 2) : p = 0 ∨ p = 1 := by
    fin_cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h2 p₁ with rfl | rfl <;> rcases h2 p₂ with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide, zSign_mul_self]
private lemma onsiteZ2SqDiag_unit (g : Multiplicative (ZMod 2 × ZMod 2)) (y : Fin 4) :
    star (onsiteZ2SqDiag g y) * onsiteZ2SqDiag g y = 1 := by
  dsimp only [onsiteZ2SqDiag]
  by_cases hp : g.toAdd.1 = 0 <;> by_cases hq : g.toAdd.2 = 0 <;>
    simp [hp, hq, star_zSign, zSign_mul_self, mul_left_comm, mul_assoc]

/-- On-site unitary `ℤ₂ × ℤ₂` representation on qubit-plus-ancilla sites `Fin 4` acting by
`Z ⊗ I` for the first generator and `I ⊗ Z` for the second (`arXiv:2404.15883`, §6.3). -/
def onsiteZ2SqAction : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin 4) ℂ where
  toFun g := ⟨Matrix.diagonal (onsiteZ2SqDiag g), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ onsiteZ2SqDiag_unit g i)⟩
  map_one' := Subtype.ext (by
    change Matrix.diagonal _ = 1; rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by simp [onsiteZ2SqDiag]))
  map_mul' g h := Subtype.ext (by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    simp only [onsiteZ2SqDiag, toAdd_mul, Prod.fst_add, Prod.snd_add, zSign_ite_mul]; ring)
/-- Blocked `L`-site on-site unitary `ℤ₂ × ℤ₂` action on `Fin (4 ^ L)` (`arXiv:2404.15883`,
§6.3). -/
def onsiteZ2SqBlock (L : ℕ) :
    Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin (4 ^ L)) ℂ where
  toFun g := ⟨Matrix.diagonal fun y ↦
      ∏ r : Fin L, onsiteZ2SqDiag g ((blockFinEquiv 4 L).symm y r), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext y; dsimp only [Pi.star_apply]; rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun r _ ↦ by exact onsiteZ2SqDiag_unit g _⟩
  map_one' := Subtype.ext (by
    change Matrix.diagonal _ = 1; rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun _ ↦ Finset.prod_eq_one fun _ _ ↦ by
      simp [onsiteZ2SqDiag]))
  map_mul' g h := Subtype.ext (by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext y; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [onsiteZ2SqDiag, toAdd_mul, Prod.fst_add, Prod.snd_add, zSign_ite_mul]; ring)

/-! ### Disentangled SIMPS tensor and virtual cohomology transport -/

private def simpsToMPSRight {D_S : ℕ}
    (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ) : MPSTensor 2 (2 * D_S) :=
  fun x ↦ Matrix.of fun u v ↦
    let lu := (finProdFinEquiv (m := 2) (n := D_S)).symm u
    let rv := (finProdFinEquiv (m := 2) (n := D_S)).symm v
    if rv.1 = x then S lu.1 rv.1 lu.2 rv.2 else 0
private lemma mpv_simpsToMPSRight {D_S : ℕ}
    (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ) (N : ℕ) [NeZero N] :
    (mpv (simpsToMPSRight S) : (Fin N → Fin 2) → ℂ) = simpsState S N := by
  let D (x : Fin 2) : Matrix (Fin (2 * D_S)) (Fin (2 * D_S)) ℂ :=
    Matrix.diagonal fun u ↦ if ((finProdFinEquiv (m := 2) (n := D_S)).symm u).1 = x then 1 else 0
  let M : Matrix (Fin (2 * D_S)) (Fin (2 * D_S)) ℂ := Matrix.of fun u v ↦
    let lu := (finProdFinEquiv (m := 2) (n := D_S)).symm u
    let rv := (finProdFinEquiv (m := 2) (n := D_S)).symm v
    S lu.1 rv.1 lu.2 rv.2
  have hL (x : Fin 2) : simpsToMPS S x = D x * M := by
    ext u v; obtain ⟨⟨a, α⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨c, β⟩, rfl⟩ := finProdFinEquiv.surjective v
    rw [Matrix.diagonal_mul, simpsToMPS_apply]; simp [M]
  have hR (x : Fin 2) : simpsToMPSRight S x = M * D x := by
    ext u v; obtain ⟨⟨a, α⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨c, β⟩, rfl⟩ := finProdFinEquiv.surjective v
    rw [Matrix.mul_diagonal]; simp [simpsToMPSRight, M]
  have hev (w : List (Fin 2)) (hw : 0 < w.length) :
      Kraus.evalWord (simpsToMPSRight S) w * M = M * Kraus.evalWord (simpsToMPS S) w := by
    induction w with
    | nil => simp at hw
    | cons x w ih =>
      cases w with
      | nil => simp [hL, hR, Matrix.mul_assoc]
      | cons y w' =>
        rw [Kraus.evalWord_cons (w := y :: w'), Matrix.mul_assoc, ih (by simp),
          ← Matrix.mul_assoc, hR, Kraus.evalWord_cons (w := y :: w'), hL]
        simp only [Matrix.mul_assoc]
  funext σ; rw [← mpv_simpsToMPS S N, mpv_eq, coeff_eq, mpv_eq, coeff_eq]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [List.ofFn_succ, Kraus.evalWord_cons, hR, Matrix.mul_assoc, Matrix.trace_mul_comm M,
    Matrix.mul_assoc, Kraus.evalWord_cons, hL]
  cases n with
  | zero => simp [List.ofFn_zero]
  | succ _ => rw [hev _ (by simp), ← Matrix.mul_assoc]
private def disentangledSimpsMPS {D_S : ℕ}
    (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ) : MPSTensor 4 (2 * D_S) :=
  fun y ↦ Matrix.of fun u v ↦
    let lu := (finProdFinEquiv (m := 2) (n := D_S)).symm u
    let rv := (finProdFinEquiv (m := 2) (n := D_S)).symm v
    if rv.1 = bit0 y ∧ bit1 y = (if lu.1 = 1 ∧ rv.1 = 1 then 1 else 0)
    then S lu.1 rv.1 lu.2 rv.2 else 0
private lemma mpv_disentangledSimpsMPS {D_S : ℕ}
    (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ) (N : ℕ) (hN : 0 < N) :
    (mpv (disentangledSimpsMPS S) : (Fin N → Fin 4) → ℂ) =
      mpv (actTensor toffoliMPU (rotatePhysical ancEmbed (simpsToMPSRight S))) := by
  let T := actTensor toffoliMPU (rotatePhysical ancEmbed (simpsToMPSRight S))
  let C := disentangledSimpsMPS S
  let P : Matrix (Fin (2 * D_S)) (Fin (2 * (2 * D_S))) ℂ := Matrix.of fun u x ↦
    if x = finProdFinEquiv (((finProdFinEquiv (m := 2) (n := D_S)).symm u).1, u) then 1 else 0
  have hTe (y : Fin 4) (l r a c : Fin 2) (α β : Fin D_S) :
      T y (finProdFinEquiv (l, finProdFinEquiv (a, α)))
          (finProdFinEquiv (r, finProdFinEquiv (c, β))) =
        if r = c ∧ c = bit0 y ∧ bit1 y = (if l = 1 ∧ c = 1 then 1 else 0)
        then S a c α β else 0 := by
    have htof (x' : Fin 2) : toffoliMPU (y, mk4 x' 0) l r =
        if r = x' ∧ x' = bit0 y ∧ bit1 y = (if l = 1 ∧ x' = 1 then 1 else 0)
        then 1 else 0 := by
      rw [toffoliMPU_apply]
      exact if_congr (by revert y x' l r; decide +kernel) rfl rfl
    simp only [T, actTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.sum_apply, Matrix.kroneckerMap_apply, rotatePhysical_apply]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hanc (x' : Fin 2) : (∑ z : Fin 4, toffoliMPU (y, z) l r *
          (ancEmbed z x' • simpsToMPSRight S x') (finProdFinEquiv (a, α))
            (finProdFinEquiv (c, β))) = toffoliMPU (y, mk4 x' 0) l r *
          simpsToMPSRight S x' (finProdFinEquiv (a, α)) (finProdFinEquiv (c, β)) := by
      rw [Fintype.sum_eq_single (mk4 x' 0) fun z hz ↦ by simp [ancEmbed, hz]]; simp [ancEmbed]
    simp_rw [hanc, htof]
    rw [Fintype.sum_eq_single c fun x' hx' ↦ by simp [simpsToMPSRight, hx'.symm]]
    simp only [simpsToMPSRight, Matrix.of_apply, Equiv.symm_apply_apply, ite_true]
    by_cases h1 : r = c <;> by_cases h2 : c = bit0 y <;>
      by_cases h3 : bit1 y = (if l = 1 ∧ c = 1 then 1 else 0) <;> simp [h1, h2, h3]
  have hTQP (y : Fin 4) : T y * (Pᵀ * P) = T y := by
    have hQP_diag : Pᵀ * P = Matrix.diagonal fun x : Fin (2 * (2 * D_S)) ↦
        let px := (finProdFinEquiv (m := 2) (n := 2 * D_S)).symm x
        if px.1 = ((finProdFinEquiv (m := 2) (n := D_S)).symm px.2).1 then 1 else 0 := by
      ext x z; obtain ⟨⟨l, u⟩, rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨⟨r, v⟩, rfl⟩ := finProdFinEquiv.surjective z
      rw [Matrix.mul_apply, Fintype.sum_eq_single v fun w hw ↦ by
        have h0 : P w (finProdFinEquiv (r, v)) = 0 := by
          simp only [P, Matrix.of_apply, ite_eq_right_iff]; intro h
          exact (hw (congrArg Prod.snd (finProdFinEquiv.injective h)).symm).elim
        simp [h0]]
      simp only [P, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
        Equiv.symm_apply_apply, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hlv : l = v.divNat <;> by_cases huv : u = v <;> by_cases hrv : r = v.divNat <;>
        simp [hlv, huv, hrv, eq_comm]
    rw [hQP_diag]; ext x z; obtain ⟨⟨l, u⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨a, α⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨r, v⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain ⟨⟨c, β⟩, rfl⟩ := finProdFinEquiv.surjective v
    rw [Matrix.mul_diagonal]; simp only [Equiv.symm_apply_apply]
    by_cases hrc : r = c; · subst hrc; simp
    · simp [hrc, hTe]
  have hPTQ (y : Fin 4) : P * T y * Pᵀ = C y := by
    ext u v; obtain ⟨⟨a, α⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨c, β⟩, rfl⟩ := finProdFinEquiv.surjective v
    rw [Matrix.mul_apply, Fintype.sum_eq_single (finProdFinEquiv (c, finProdFinEquiv (c, β)))
      fun z hz ↦ by simp [P, Matrix.transpose_apply, hz], Matrix.mul_apply,
      Fintype.sum_eq_single (finProdFinEquiv (a, finProdFinEquiv (a, α)))
      fun x hx ↦ by simp [P, hx]]; simp [P, hTe, C, disentangledSimpsMPS]
  have heval (w : List (Fin 4)) (hw : 0 < w.length) :
      Kraus.evalWord C w = P * Kraus.evalWord T w * Pᵀ := by
    induction w with
    | nil => simp at hw
    | cons i w ih =>
      cases w with
      | nil => simp [hPTQ]
      | cons j w' =>
        rw [Kraus.evalWord_cons, ih (by simp), Kraus.evalWord_cons, ← hPTQ i]
        have ha : P * T i * Pᵀ * (P * (T j * Kraus.evalWord T w') * Pᵀ) =
            P * (T i * (Pᵀ * P) * (T j * Kraus.evalWord T w')) * Pᵀ := by
          simp only [Matrix.mul_assoc]
        rw [ha, hTQP, ← Kraus.evalWord_cons, ← Kraus.evalWord_cons]
  funext σ; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [mpv_eq, coeff_eq, mpv_eq, coeff_eq, heval _ (by simp), Matrix.mul_assoc P,
    Matrix.trace_mul_comm P, Matrix.mul_assoc, List.ofFn_succ', List.concat_eq_append,
    Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
    Matrix.mul_assoc, hTQP]
private abbrev onsiteGroupFamily {G : Type} [Group G] {d : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ) : GroupFamily G (Fin d) where
  bondDim _ := 1; bondDim_pos _ := one_pos
  tensor g p := Matrix.of fun _ _ ↦ (U g : Matrix (Fin d) (Fin d) ℂ) p.1 p.2
private def onsiteFusionData {G : Type} [Group G] {d : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ) : (onsiteGroupFamily U).FusionData where
  V _ _ := (1 : Matrix (Fin 1) (Fin 1) ℂ); W _ _ := (1 : Matrix (Fin 1) (Fin 1) ℂ)
  isReduction g h := IsReduction.iff_forall_evalWord.mpr fun w ↦ by
    simp only [Matrix.one_mul, Matrix.mul_one]
    have hfun : mulTensor ((onsiteGroupFamily U).tensor g) ((onsiteGroupFamily U).tensor h) =
        (onsiteGroupFamily U).tensor (g * h) := funext fun ⟨i, j⟩ ↦ by
      ext l r; fin_cases l; fin_cases r
      change mulTensor ((onsiteGroupFamily U).tensor g) ((onsiteGroupFamily U).tensor h) (i, j)
        (finProdFinEquiv (0, 0)) (finProdFinEquiv (0, 0)) = _
      rw [mulTensor_apply]
      have hm := congrFun (congrFun (show ((U g : Matrix _ _ ℂ) * (U h : Matrix _ _ ℂ)) =
        (U (g * h) : Matrix _ _ ℂ) from by rw [← Submonoid.coe_mul, ← U.map_mul]) i) j
      rw [Matrix.mul_apply] at hm
      simpa [Matrix.sum_apply, Matrix.kroneckerMap_apply, -map_mul] using hm
    rw [hfun]
private def e1Equiv (D : ℕ) : Fin (1 * D) ≃ Fin D :=
  (finProdFinEquiv (m := 1) (n := D)).symm.trans (Equiv.uniqueProd (Fin D) (Fin 1))
private lemma actTensor_onsiteGroupFamily {G : Type} [Group G] {d D : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ) (A : MPSTensor d D) (g : G) (i : Fin d) :
    actTensor ((onsiteGroupFamily U).tensor g) A i =
      (twistedTensor A ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U) g i).submatrix
        (e1Equiv D) (e1Equiv D) := by
  ext x y; obtain ⟨⟨l, α⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨r, β⟩, rfl⟩ := finProdFinEquiv.surjective y; fin_cases l; fin_cases r
  simp [actTensor_apply, onsiteGroupFamily, twistedTensor, e1Equiv, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
private lemma mpv_actTensor_onsiteGroupFamily {G : Type} [Group G] {d D : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ) (A : MPSTensor d D) (g : G) (N : ℕ) :
    (mpv (actTensor ((onsiteGroupFamily U).tensor g) A) : (Fin N → Fin d) → ℂ) =
      mpv (twistedTensor A ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U) g) := by
  funext σ; rw [mpv_eq, coeff_eq, mpv_eq, coeff_eq]
  have hsub : Kraus.evalWord (actTensor ((onsiteGroupFamily U).tensor g) A) (List.ofFn σ) =
      (Kraus.evalWord (twistedTensor A ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U) g)
        (List.ofFn σ)).submatrix (e1Equiv D) (e1Equiv D) := by
    generalize List.ofFn σ = w; induction w with
    | nil => ext x y; simp [Matrix.one_apply]
    | cons i w ih =>
      rw [Kraus.evalWord_cons, Kraus.evalWord_cons, actTensor_onsiteGroupFamily, ih,
        Matrix.submatrix_mul_equiv]
  rw [hsub, Matrix.trace_submatrix_equiv]
private def onsiteActionData {G : Type} [Group G] {d D : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ) {A : MPSTensor d D}
    {ω : ScalarCocycle G} (ρ : ProjectiveRepresentation (D := D) ω)
    (hρ : ∀ g i, twistedTensor A ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U) g i =
      (ρ.X g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((ρ.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :
    (onsiteGroupFamily U).ActionData A where
  V g := (((ρ.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ).submatrix
    (Equiv.refl (Fin D)) (e1Equiv D)
  W g := (ρ.X g⁻¹ : Matrix (Fin D) (Fin D) ℂ).submatrix (e1Equiv D) (Equiv.refl (Fin D))
  isReduction g := IsReduction.iff_forall_evalWord.mpr fun w ↦ by
    let Vg := (((ρ.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ).submatrix
      (Equiv.refl (Fin D)) (e1Equiv D)
    have hstep (i : Fin d) : Vg * actTensor ((onsiteGroupFamily U).tensor g) A i = A i * Vg := by
      rw [actTensor_onsiteGroupFamily, Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) (e1Equiv D)
        (e1Equiv D), hρ g i, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gl_inv_mul,
        Matrix.one_mul]
      exact (Matrix.submatrix_mul_equiv (A i) _ (Equiv.refl _) (Equiv.refl _) (e1Equiv D)).symm
    have hw : Vg * Kraus.evalWord (actTensor ((onsiteGroupFamily U).tensor g) A) w =
        Kraus.evalWord A w * Vg := by
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ← Matrix.mul_assoc, hstep,
          Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
    change Vg * Kraus.evalWord (actTensor ((onsiteGroupFamily U).tensor g) A) w * _ = _
    rw [hw, Matrix.mul_assoc, Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) (e1Equiv D)
      (Equiv.refl _), gl_inv_mul, Matrix.submatrix_one_equiv, Matrix.mul_one]
private lemma onsiteActionData_actV_eq {G : Type} [Group G] {d D : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ) {A : MPSTensor d D}
    {ω : ScalarCocycle G} (ρ : ProjectiveRepresentation (D := D) ω)
    (hρ : ∀ g i, twistedTensor A ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U) g i =
      (ρ.X g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((ρ.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) (g h : G) :
    (onsiteActionData U ρ hρ).actV g h =
      ((ω (h⁻¹, g⁻¹))⁻¹ : ℂˣ) •
        (onsiteActionData U ρ hρ).fuseV (onsiteFusionData U) g h := by
  let Xi (x : G) : Matrix (Fin D) (Fin D) ℂ := ((ρ.X x)⁻¹ : GL (Fin D) ℂ)
  have hinv_mul : Xi g⁻¹ * Xi h⁻¹ =
      (((ω (h⁻¹, g⁻¹))⁻¹ : ℂˣ) : ℂ) • Xi (g * h)⁻¹ := by
    have hm : (ρ.X h⁻¹ : Matrix (Fin D) (Fin D) ℂ) * (ρ.X g⁻¹ : Matrix _ _ ℂ) =
        (ω (h⁻¹, g⁻¹) : ℂ) • (ρ.X (g * h)⁻¹ : Matrix (Fin D) (Fin D) ℂ) := by
      simpa [mul_inv_rev] using ρ.map_mul' h⁻¹ g⁻¹
    have h1 := congrArg (fun M ↦ Xi g⁻¹ * Xi h⁻¹ * M * Xi (g * h)⁻¹) hm
    rw [Matrix.mul_assoc (Xi g⁻¹), ← Matrix.mul_assoc (Xi h⁻¹), gl_inv_mul, Matrix.one_mul,
      gl_inv_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, gl_mul_inv,
      Matrix.mul_one] at h1
    simpa [smul_smul, Units.val_inv_eq_inv_val, Units.inv_mul] using
      congrArg ((((ω (h⁻¹, g⁻¹))⁻¹ : ℂˣ) : ℂ) • ·) h1.symm
  ext α x; obtain ⟨⟨c, β⟩, rfl⟩ := finProdFinEquiv.surjective x
  have hc : c = finProdFinEquiv (0, 0) := Fin.ext (by
    have hlt := c.isLt; dsimp only [onsiteGroupFamily] at hlt; change c.val = 0; omega)
  subst hc
  have hassoc (z : Fin (1 * (1 * D))) :
      mulTensorAssocInvMatrix 1 1 D z (finProdFinEquiv (finProdFinEquiv (0, 0), β)) =
        if z = finProdFinEquiv (0, finProdFinEquiv (0, β)) then 1 else 0 := by
    rw [mulTensorAssocInvMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp only [Option.mem_def, Option.some.injEq]
    exact if_congr (by rw [Equiv.symm_apply_eq]; simp [mulTensorAssocEquiv]) rfl rfl
  simp only [ActionData.actV, ActionData.fuseV, Matrix.smul_apply, Units.smul_def, smul_eq_mul]
  rw [Matrix.mul_apply, Fintype.sum_eq_single (finProdFinEquiv (0, finProdFinEquiv (0, β)))
    fun z hz ↦ by simp [hassoc z, hz], hassoc]; simp only [ite_true, mul_one]
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one,
    Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one]
  simp only [onsiteActionData, onsiteFusionData, idKron, kronId, e1Equiv, Matrix.submatrix_apply,
    Equiv.refl_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.uniqueProd_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ,
    show ((0 : Fin (1 * 1)) = finProdFinEquiv (0, 0)) ↔ True from iff_true_intro rfl]
  simpa [Xi, Matrix.mul_apply] using congrFun (congrFun hinv_mul α) β

private lemma zSign_ite_one (a c : Fin 2) :
    zSign (if a = 1 ∧ c = 1 then 1 else 0) = czSign a c := by
  rw [czSign, zSign]
  exact congrArg _ (by revert a c; decide +kernel)

/-- **Virtual cohomology preservation under Toffoli disentangling:** for any split-index
symmetric tensor `S` (`0 < D_S`) with projective representation `ρ`, any MPS realization `A`
of `S`, and any disentangled realization `B` (`0 < D_B`) whose `L₀`-block `tensorBlockFin B L₀`
is injective, `tensorBlockFin B L₀` carries a virtual projective representation `ρ'` under
`onsiteZ2SqBlock L₀` with `[ω'] = [ω]` in `H²(ℤ₂ × ℤ₂, ℂˣ)` (`arXiv:2404.15883`,
§6.3). -/
theorem exists_disentangled_injective_rep {D_S D_A D_B L₀ : ℕ} (hDS : 0 < D_S)
    (hDB : 0 < D_B) (hL₀ : 0 < L₀)
    {S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D_S) ω} (hS : IsSplitIndexSymmetric S ρ)
    {A : MPSTensor 2 D_A}
    (hEq : ∀ (N : ℕ) [NeZero N], (mpv A : (Fin N → Fin 2) → ℂ) = simpsState S N)
    {B : MPSTensor 4 D_B} (hB_mpv : ∀ N : ℕ, 0 < N →
      (mpv B : (Fin N → Fin 4) → ℂ) = mpv (actTensor toffoliMPU (rotatePhysical ancEmbed A)))
    (hB_inj : Kraus.IsInjective (tensorBlockFin B L₀)) :
    ∃ (ω' : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2)))
      (ρ' : ProjectiveRepresentation (D := D_B) ω'),
      (∀ g i, twistedTensor (tensorBlockFin B L₀)
          ((Matrix.unitaryGroup (Fin (4 ^ L₀)) ℂ).subtype.comp (onsiteZ2SqBlock L₀)) g i =
        (ρ'.X (g⁻¹) : Matrix (Fin D_B) (Fin D_B) ℂ) * tensorBlockFin B L₀ i *
          (((ρ'.X (g⁻¹))⁻¹ : GL (Fin D_B) ℂ) : Matrix (Fin D_B) (Fin D_B) ℂ)) ∧
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ' hDB)) =
        groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ hDS)) := by
  let U₀ := onsiteZ2SqBlock L₀; let C := disentangledSimpsMPS S
  let CL := tensorBlockFin C L₀; let BL := tensorBlockFin B L₀
  have hSame : SameMPV₂Pos CL BL := fun N hN σ ↦ by
    rw [mpv_tensorBlockFin C, mpv_tensorBlockFin B]
    have hM := Nat.mul_pos hN hL₀; have : NeZero (N * L₀) := ⟨hM.ne'⟩; refine congrFun ?_ _
    have hm {d' D'} (M : MPOTensor d' 2) (X : MPSTensor d' D') :
        (mpv (actTensor M X) : (Fin (N * L₀) → Fin d') → ℂ) = mpo M (N * L₀) *ᵥ mpv X :=
      (mpo_mulVec_mpv M X (N * L₀)).symm
    rw [mpv_disentangledSimpsMPS S (N * L₀) hM, hB_mpv (N * L₀) hM, hm, hm,
      mpv_rotatePhysical_eq_piKronecker_mulVec, mpv_rotatePhysical_eq_piKronecker_mulVec,
      mpv_simpsToMPSRight, hEq (N * L₀)]
  let Dz (g : Multiplicative (ZMod 2 × ZMod 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun a : Fin 2 ↦ if g.toAdd.1 = 0 then 1 else zSign a
  have hDz_mul (g h) : Dz g * Dz h = Dz (g * h) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext a; simp [toAdd_mul, zSign_ite_mul]
  have hDz_sq (g) : Dz g * Dz g = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext a
    by_cases hp : g.toAdd.1 = 0 <;> simp [hp, zSign_mul_self]
  let zMat (g) : Matrix (Fin (2 * D_S)) (Fin (2 * D_S)) ℂ :=
    (Dz g ⊗ₖ (ρ.X g : Matrix _ _ ℂ)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  let zMatInv (g) : Matrix (Fin (2 * D_S)) (Fin (2 * D_S)) ℂ :=
    (Dz g ⊗ₖ (((ρ.X g)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm
  let ρC : ProjectiveRepresentation (D := 2 * D_S) ω :=
    { X := fun g ↦ ⟨zMat g, zMatInv g,
        by rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hDz_sq, gl_mul_inv,
            Matrix.one_kronecker_one, Matrix.submatrix_one_equiv],
        by rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hDz_sq, gl_inv_mul,
            Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]⟩
      map_mul' := fun g h ↦ by
        change zMat g * zMat h = (ω (g, h) : ℂ) • zMat (g * h)
        rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hDz_mul, ρ.map_mul']
        ext x y; simp [zMat, Matrix.kroneckerMap_apply, mul_left_comm] }
  have hginv (g : Multiplicative (ZMod 2 × ZMod 2)) : g⁻¹ = g := by
    apply Multiplicative.toAdd.injective; rw [toAdd_inv]; ext <;> exact CharTwo.neg_eq _
  have hC_cov (g : Multiplicative (ZMod 2 × ZMod 2)) (y : Fin 4) :
      onsiteZ2SqDiag g y • C y = (ρC.X g⁻¹ : Matrix _ _ ℂ) * C y *
        (((ρC.X g⁻¹)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) := by
    rw [hginv g]; ext u v; obtain ⟨⟨a, α⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨c, β⟩, rfl⟩ := finProdFinEquiv.surjective v
    change onsiteZ2SqDiag g y * C y _ _ = (zMat g * C y * zMatInv g) _ _
    have hL (w) : (zMat g * C y) (finProdFinEquiv (a, α)) w =
        (if g.toAdd.1 = 0 then 1 else zSign a) * ∑ γ,
          (ρ.X g : Matrix _ _ ℂ) α γ * C y (finProdFinEquiv (a, γ)) w := by
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
        Fintype.sum_eq_single a fun b hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [zMat, Dz, hb.symm]]
      simp [zMat, Dz, Finset.mul_sum, mul_assoc]
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]; simp_rw [hL]
    rw [Fintype.sum_eq_single c fun b hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [zMatInv, Dz, hb]]
    simp only [zMatInv, Dz, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, C, disentangledSimpsMPS,
      Matrix.of_apply]
    by_cases hcond : c = bit0 y ∧ bit1 y = (if a = 1 ∧ c = 1 then 1 else 0)
    · have ht : _ ↔ True := iff_true_intro hcond; simp only [ht, ite_true]
      let Rg : Matrix (Fin D_S) (Fin D_S) ℂ := ρ.X g
      let Rgi : Matrix (Fin D_S) (Fin D_S) ℂ := ((ρ.X g)⁻¹ : GL (Fin D_S) ℂ)
      have hSconj : Rg * S a c * Rgi = splitLegPhase g a c • S a c := by
        rw [hS g a c, Matrix.smul_mul, Matrix.mul_assoc, gl_mul_inv, Matrix.mul_one]
      have hmat : (∑ γ : Fin D_S, ((if g.toAdd.1 = 0 then 1 else zSign a) *
            ∑ δ : Fin D_S, Rg α δ * S a c δ γ) *
            ((if g.toAdd.1 = 0 then 1 else zSign c) * Rgi γ β)) =
          (if g.toAdd.1 = 0 then 1 else zSign a) * (if g.toAdd.1 = 0 then 1 else zSign c) *
            ((Rg * S a c * Rgi) α β) := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmat, hSconj, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; congr 1
      rcases hcond with ⟨hc, hb⟩
      have hcz : czSign a c = zSign (bit1 y) := by rw [hb, zSign_ite_one]
      simp only [onsiteZ2SqDiag, splitLegPhase, ← hc, hcz]
      by_cases hp : g.toAdd.1 = 0 <;> by_cases hq : g.toAdd.2 = 0 <;>
        simp only [hp, hq, ite_true, ite_false, one_mul, mul_one]
      · linear_combination -zSign c * zSign_mul_self a
      · linear_combination -(zSign c * zSign (bit1 y)) * zSign_mul_self a
    · simp [hcond]
  have hCL_cov (g : Multiplicative (ZMod 2 × ZMod 2)) (i : Fin (4 ^ L₀)) :
      twistedTensor CL ((Matrix.unitaryGroup (Fin (4 ^ L₀)) ℂ).subtype.comp U₀) g i =
        (ρC.X g⁻¹ : Matrix _ _ ℂ) * CL i *
          (((ρC.X g⁻¹)⁻¹ : GL (Fin (2 * D_S)) ℂ) : Matrix _ _ ℂ) := by
    simp only [twistedTensor, MonoidHom.comp_apply, Submonoid.coe_subtype, U₀, onsiteZ2SqBlock,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, CL, tensorBlockFin, Kraus.reindexPhysical,
      Kraus.block_apply, evalWord_ofFn_eq_prod, ← List.prod_ofFn_smul]; simp_rw [hC_cov]
    let X : GL (Fin (2 * D_S)) ℂ := ρC.X g⁻¹
    let Xm : Matrix (Fin (2 * D_S)) (Fin (2 * D_S)) ℂ := X
    let Xi : Matrix (Fin (2 * D_S)) (Fin (2 * D_S)) ℂ := (X⁻¹ : GL (Fin (2 * D_S)) ℂ)
    have hconj : ∀ {k : ℕ} (f : Fin k → Matrix (Fin (2 * D_S)) (Fin (2 * D_S)) ℂ), 0 < k →
        (List.ofFn fun r ↦ Xm * f r * Xi).prod = Xm * (List.ofFn f).prod * Xi := by
      intro k; induction k with
      | zero => intro _ hk; omega
      | succ k ih =>
        intro f _; cases k with
        | zero => simp
        | succ k' =>
          rw [List.ofFn_succ (f := fun r ↦ Xm * f r * Xi), List.prod_cons,
            ih (fun r ↦ f r.succ) (by omega), List.ofFn_succ (f := f), List.prod_cons]
          have hcancel : Xm * f 0 * Xi * (Xm * (List.ofFn fun r ↦ f r.succ).prod * Xi) =
              Xm * f 0 * (Xi * Xm) * (List.ofFn fun r ↦ f r.succ).prod * Xi := by
            simp only [Matrix.mul_assoc]
          rw [hcancel, gl_inv_mul X, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    exact hconj (fun r ↦ C ((blockFinEquiv 4 L₀).symm i r)) hL₀
  have hCL_inv (g) : FixesMPV ((onsiteGroupFamily U₀).tensor g) CL := fun N _ ↦ by
    rw [mpo_mulVec_mpv, mpv_actTensor_onsiteGroupFamily]
    exact funext fun σ ↦ (GaugeEquiv.sameMPV ⟨ρC.X g⁻¹, fun i ↦ hCL_cov g i⟩ N σ).symm
  have hBL_symm : IsOnSiteSymmetric BL
      ((Matrix.unitaryGroup (Fin (4 ^ L₀)) ℂ).subtype.comp U₀) := fun g N ↦ by
    cases N with
    | zero => intro σ; simp [mpv_eq, coeff_eq, Matrix.trace_one]
    | succ n =>
      intro σ
      rw [← congrFun (mpv_actTensor_onsiteGroupFamily U₀ BL g (n + 1)) σ,
        ← congrFun (mpo_mulVec_mpv ((onsiteGroupFamily U₀).tensor g) BL (n + 1)) σ,
        show (mpv BL : (Fin (n + 1) → Fin (4 ^ L₀)) → ℂ) = mpv CL from
          funext fun τ ↦ (hSame (n + 1) (Nat.succ_pos n) τ).symm]
      exact (congrFun (hCL_inv g (n + 1) (Nat.succ_pos n)) σ).symm
  obtain ⟨ω', ρ', hρ'⟩ := virtual_rep_of_symmetric_injective BL hB_inj
    ((Matrix.unitaryGroup (Fin (4 ^ L₀)) ℂ).subtype.comp U₀) hBL_symm
  have hρ'_norm : ∀ g i,
      twistedTensor BL ((Matrix.unitaryGroup (Fin (4 ^ L₀)) ℂ).subtype.comp U₀) g i =
        (ρ'.X g⁻¹ : Matrix (Fin D_B) (Fin D_B) ℂ) * BL i *
          (((ρ'.X g⁻¹)⁻¹ : GL (Fin D_B) ℂ) : Matrix (Fin D_B) (Fin D_B) ℂ) := hρ'
  refine ⟨ω', ρ', hρ'_norm, ?_⟩
  let adC := onsiteActionData U₀ ρC hCL_cov; let adB := onsiteActionData U₀ ρ' hρ'_norm
  obtain ⟨γ, hγ⟩ := ActionData.exists_lSymbol_eq_coboundary_mul_of_sameMPV₂Pos
    (onsiteFusionData U₀) adC hCL_inv hB_inj.isNormal hDB hSame adB
    (fun p ↦ (ω (p.2⁻¹, p.1⁻¹))⁻¹) (fun g h ↦ ⟨0, fun w _ ↦ by
      rw [onsiteActionData_actV_eq U₀ ρC hCL_cov g h, Units.smul_def, Matrix.smul_mul]⟩)
  have hBL_inv (g) : FixesMPV ((onsiteGroupFamily U₀).tensor g) BL := fun N hN ↦ by
    simpa only [show (mpv BL : (Fin N → Fin (4 ^ L₀)) → ℂ) = mpv CL from
      funext fun τ ↦ (hSame N hN τ).symm] using hCL_inv g N hN
  have hB_l (g h) : PermutationCochains.twoCochainEquiv.symm
      (adB.lSymbol (onsiteFusionData U₀)) () g h = (ω' (h⁻¹, g⁻¹))⁻¹ := by
    apply Units.ext; symm
    refine ActionData.eq_lSymbol_of_isDressedProportional (onsiteFusionData U₀) adB
      hB_inj.isNormal hDB hBL_inv g h ⟨0, fun w _ ↦ by
        rw [onsiteActionData_actV_eq U₀ ρ' hρ'_norm g h, Units.smul_def, Matrix.smul_mul]⟩
  rw [MPSTensor.MPOSymmetry.H2π_eq_iff_commPhase_klein_eq]; apply Units.ext
  have h1 := congrArg Units.val ((hB_l zmod2SqGenZ zmod2SqGenCZ).symm.trans
    (hγ zmod2SqGenZ zmod2SqGenCZ))
  have h2 := congrArg Units.val ((hB_l zmod2SqGenCZ zmod2SqGenZ).symm.trans
    (hγ zmod2SqGenCZ zmod2SqGenZ))
  simp only [hginv, zmod2Sq_mul_comm zmod2SqGenCZ zmod2SqGenZ, Units.val_mul,
    Units.val_inv_eq_inv_val] at h1 h2
  simp only [ScalarCocycle.commPhase, Units.val_mul, Units.val_inv_eq_inv_val]
  have hne : ∀ u : ℂˣ, (u : ℂ) ≠ 0 := Units.ne_zero
  have hr : (ω' (zmod2SqGenZ, zmod2SqGenCZ) : ℂ)⁻¹ /
      (ω' (zmod2SqGenCZ, zmod2SqGenZ) : ℂ)⁻¹ = (ω (zmod2SqGenZ, zmod2SqGenCZ) : ℂ)⁻¹ /
      (ω (zmod2SqGenCZ, zmod2SqGenZ) : ℂ)⁻¹ := by rw [h1, h2]; field_simp [hne]
  field_simp [hne] at hr ⊢; linear_combination -hr
/-! ### Blocked Toffoli split: boundary gates, internal gates, and commutation laws -/

/-- The first bit of the `r`-th site of a block. -/
def blkX {L₀ : ℕ} (y : Fin (4 ^ L₀)) (r : Fin L₀) : Fin 2 :=
  bit0 ((blockFinEquiv 4 L₀).symm y r)
/-- Right-boundary control-zero projector on `L₀`-site blocks `Fin (4 ^ L₀)`. -/
def blockQ₀ {L₀ : ℕ} (hL₀ : 0 < L₀) : Matrix (Fin (4 ^ L₀)) (Fin (4 ^ L₀)) ℂ :=
  Matrix.diagonal fun y ↦ if blkX y ⟨L₀ - 1, by omega⟩ = 0 then 1 else 0
/-- Right-boundary control-one projector on `L₀`-site blocks `Fin (4 ^ L₀)`. -/
def blockQ₁ {L₀ : ℕ} (hL₀ : 0 < L₀) : Matrix (Fin (4 ^ L₀)) (Fin (4 ^ L₀)) ℂ :=
  Matrix.diagonal fun y ↦ if blkX y ⟨L₀ - 1, by omega⟩ = 1 then 1 else 0
/-- Left-boundary Pauli-`Z` operator on the first data qubit of an `L₀`-site block. -/
def blockZ₀ {L₀ : ℕ} (hL₀ : 0 < L₀) : Matrix (Fin (4 ^ L₀)) (Fin (4 ^ L₀)) ℂ :=
  Matrix.diagonal fun y ↦ zSign (blkX y ⟨0, hL₀⟩)

/-- The Toffoli flip on the first site of a block. -/
def blockΦFlip {L₀ : ℕ} (hL₀ : 0 < L₀) (y : Fin (4 ^ L₀)) : Fin (4 ^ L₀) :=
  blockFinEquiv 4 L₀ fun r ↦
    if r = ⟨0, hL₀⟩ then toffoliFlip ((blockFinEquiv 4 L₀).symm y r)
    else (blockFinEquiv 4 L₀).symm y r
private lemma blockΦFlip_x {L₀ : ℕ} (hL₀ : 0 < L₀) (y : Fin (4 ^ L₀)) (r : Fin L₀) :
    blkX (blockΦFlip hL₀ y) r = blkX y r := by
  simp only [blkX, blockΦFlip, Equiv.symm_apply_apply]; split_ifs
  · exact bit0_toffoliFlip _
  · rfl
private lemma blockΦFlip_invol {L₀ : ℕ} (hL₀ : 0 < L₀) (y : Fin (4 ^ L₀)) :
    blockΦFlip hL₀ (blockΦFlip hL₀ y) = y := by
  apply (blockFinEquiv 4 L₀).symm.injective; funext r
  simp only [blockΦFlip, Equiv.symm_apply_apply]; split_ifs
  · exact toffoliFlip_invol _
  · rfl
/-- Left-boundary CNOT gate `Φ` acting on subsite `0` of an `L₀`-site block. -/
def blockΦ {L₀ : ℕ} (hL₀ : 0 < L₀) : Matrix (Fin (4 ^ L₀)) (Fin (4 ^ L₀)) ℂ :=
  Matrix.of fun y z ↦ if y = blockΦFlip hL₀ z then 1 else 0

/-- The Toffoli steps inside a block, each controlled by the first bit of the site before it. -/
def blockTintFlip (L₀ : ℕ) (y : Fin (4 ^ L₀)) : Fin (4 ^ L₀) :=
  blockFinEquiv 4 L₀ fun r ↦
    let s := (blockFinEquiv 4 L₀).symm y
    if hr : 0 < r.val then nextBit (bit0 (s ⟨r.val - 1, by omega⟩)) (s r) else s r
private lemma blockTintFlip_x {L₀ : ℕ} (y : Fin (4 ^ L₀)) (r : Fin L₀) :
    blkX (blockTintFlip L₀ y) r = blkX y r := by
  simp only [blkX, blockTintFlip, Equiv.symm_apply_apply]
  by_cases hr : 0 < r.val <;> simp [hr, nextBit, bit0_mk4]
private lemma blockTintFlip_invol (L₀ : ℕ) (y : Fin (4 ^ L₀)) :
    blockTintFlip L₀ (blockTintFlip L₀ y) = y := by
  apply (blockFinEquiv 4 L₀).symm.injective; funext r
  simp only [blockTintFlip, Equiv.symm_apply_apply]; by_cases hr : 0 < r.val
  · simp only [hr, dite_true]; have hx := blockTintFlip_x y ⟨r.val - 1, by omega⟩
    simp only [blkX, blockTintFlip, Equiv.symm_apply_apply] at hx; rw [hx]
    generalize bit0 ((blockFinEquiv 4 L₀).symm y ⟨r.val - 1, by omega⟩) = a
    generalize (blockFinEquiv 4 L₀).symm y r = w; fin_cases a <;> fin_cases w <;> rfl
  · simp [hr]
/-- Internal intra-block Toffoli unitary on `Fin (4 ^ L₀)` implementing all Toffoli gates on
adjacent internal subsites `(r - 1, r)` (`1 ≤ r < L₀`, `arXiv:2404.15883`, §6.3). -/
def blockTint (L₀ : ℕ) : Matrix (Fin (4 ^ L₀)) (Fin (4 ^ L₀)) ℂ :=
  Matrix.of fun y z ↦ if y = blockTintFlip L₀ z then 1 else 0
/-- `blockTint L₀` is unitary (`arXiv:2404.15883`, §6.3). -/
theorem blockTint_isometry (L₀ : ℕ) : (blockTint L₀)ᴴ * blockTint L₀ = 1 :=
  invol_perm_unitary (blockTintFlip L₀) (blockTintFlip_invol L₀)
/-- Bundled `EdgeMPUData (4 ^ L₀)` for the blocked boundary Toffoli MPU (`arXiv:2404.15883`,
§6.3). -/
def blockEdgeData {L₀ : ℕ} (hL₀ : 0 < L₀) : EdgeMPUData (4 ^ L₀) :=
  edgeDataOfBitPerm (fun y ↦ blkX y ⟨L₀ - 1, by omega⟩) (blockΦFlip hL₀)
    (by exact blockΦFlip_invol hL₀) (fun y ↦ by exact blockΦFlip_x hL₀ y _)

/-- Algebraic relations for `blockZ₀`, `blockΦ`, and `onsiteZ2SqBlock L₀` needed to conjugate
the on-site symmetry by the blocked boundary Toffoli MPU (`arXiv:2404.15883`, §6.3). -/
theorem block_onsite_comm_laws {L₀ : ℕ} (hL₀ : 0 < L₀)
    (g : Multiplicative (ZMod 2 × ZMod 2)) :
    let U := (onsiteZ2SqBlock L₀ g : Matrix (Fin (4 ^ L₀)) (Fin (4 ^ L₀)) ℂ)
    let Z := if g.toAdd.2 = 0 then (1 : Matrix _ _ ℂ) else blockZ₀ hL₀
    (blockΦ hL₀)ᴴ = blockΦ hL₀ ∧ (blockZ₀ hL₀)ᴴ * blockZ₀ hL₀ = 1 ∧
    blockZ₀ hL₀ * blockZ₀ hL₀ = 1 ∧
    blockZ₀ hL₀ * blockQ₀ hL₀ = blockQ₀ hL₀ * blockZ₀ hL₀ ∧
    blockZ₀ hL₀ * blockQ₁ hL₀ = blockQ₁ hL₀ * blockZ₀ hL₀ ∧
    blockZ₀ hL₀ * blockΦ hL₀ = blockΦ hL₀ * blockZ₀ hL₀ ∧
    U * blockQ₀ hL₀ = blockQ₀ hL₀ * U ∧ U * blockQ₁ hL₀ = blockQ₁ hL₀ * U ∧
    U * blockZ₀ hL₀ = blockZ₀ hL₀ * U ∧ blockΦ hL₀ * U = Z * U * blockΦ hL₀ := by
  have dcomm (f₁ f₂ : Fin (4 ^ L₀) → ℂ) : Matrix.diagonal f₁ * Matrix.diagonal f₂ =
      Matrix.diagonal f₂ * Matrix.diagonal f₁ := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; funext y; ring
  have hZsq : blockZ₀ hL₀ * blockZ₀ hL₀ = 1 :=
    (Matrix.diagonal_mul_diagonal _ _).trans ((congrArg Matrix.diagonal
      (funext fun _ ↦ zSign_mul_self _)).trans Matrix.diagonal_one)
  have hZH : (blockZ₀ hL₀)ᴴ = blockZ₀ hL₀ :=
    (Matrix.diagonal_conjTranspose _).trans
      (congrArg Matrix.diagonal (funext fun _ ↦ star_zSign _))
  refine ⟨invol_perm_herm (blockΦFlip hL₀) (blockΦFlip_invol hL₀), by rw [hZH, hZsq], hZsq,
    dcomm _ _, dcomm _ _,
    (perm_comm_diag (blockΦFlip hL₀) _ fun y ↦ by simp [blockΦFlip_x]).symm,
    dcomm _ _, dcomm _ _, dcomm _ _, ?_⟩
  ext i j; dsimp only [onsiteZ2SqBlock, MonoidHom.coe_mk, OneHom.coe_mk]
  have hZmul : (if g.toAdd.2 = 0 then (1 : Matrix (Fin (4 ^ L₀)) (Fin (4 ^ L₀)) ℂ)
      else blockZ₀ hL₀) * Matrix.diagonal (fun y ↦ ∏ r : Fin L₀,
        onsiteZ2SqDiag g ((blockFinEquiv 4 L₀).symm y r)) =
      Matrix.diagonal (fun y ↦ (if g.toAdd.2 = 0 then 1 else zSign (blkX y ⟨0, hL₀⟩)) *
        ∏ r : Fin L₀, onsiteZ2SqDiag g ((blockFinEquiv 4 L₀).symm y r)) := by
    by_cases hq : g.toAdd.2 = 0 <;> simp [hq, blockZ₀, Matrix.diagonal_mul_diagonal]
  rw [Matrix.mul_diagonal, hZmul, Matrix.diagonal_mul]; simp only [blockΦ, Matrix.of_apply]
  by_cases hij : i = blockΦFlip hL₀ j
  · subst hij; simp only [ite_true, one_mul, mul_one, blockΦFlip_x]
    have h0 : onsiteZ2SqDiag g ((blockFinEquiv 4 L₀).symm (blockΦFlip hL₀ j) ⟨0, hL₀⟩) =
        (if g.toAdd.2 = 0 then 1 else zSign (blkX j ⟨0, hL₀⟩)) *
          onsiteZ2SqDiag g ((blockFinEquiv 4 L₀).symm j ⟨0, hL₀⟩) := by
      simp only [blockΦFlip, Equiv.symm_apply_apply, ite_true, blkX, onsiteZ2SqDiag,
        bit0_toffoliFlip, show ∀ w, zSign (bit1 (toffoliFlip w)) = zSign (bit0 w) * zSign (bit1 w)
          from fun w ↦ by fin_cases w <;> simp [toffoliFlip, nextBit, bit0, bit1, mk4, zSign]]
      by_cases hq : g.toAdd.2 = 0; · simp [hq]
      · simp only [hq, ite_false]; ring
    have hrest : (∏ r ∈ Finset.univ.erase (⟨0, hL₀⟩ : Fin L₀),
          onsiteZ2SqDiag g ((blockFinEquiv 4 L₀).symm (blockΦFlip hL₀ j) r)) =
        ∏ r ∈ Finset.univ.erase (⟨0, hL₀⟩ : Fin L₀),
          onsiteZ2SqDiag g ((blockFinEquiv 4 L₀).symm j r) :=
      Finset.prod_congr rfl fun r hr ↦ by simp [blockΦFlip, Finset.ne_of_mem_erase hr]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hL₀⟩ : Fin L₀)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hL₀⟩ : Fin L₀)), h0, hrest,
      ← mul_assoc, ← mul_assoc]
    by_cases hq : g.toAdd.2 = 0 <;> simp [hq, zSign_mul_self]
  · simp [hij]
private def stepCond (k : ℕ) (hk : 0 < k) (s t : Fin k → Fin 4) (l r : Fin 2) : Prop :=
  r = bit0 (t ⟨k - 1, by omega⟩) ∧
    s ⟨0, hk⟩ = (if l = 0 then t ⟨0, hk⟩ else toffoliFlip (t ⟨0, hk⟩)) ∧
    ∀ (j : Fin k) (hj : 0 < j.val), s j = nextBit (bit0 (t ⟨j.val - 1, by omega⟩)) (t j)
/-- Exact blocked endpoint undoing: for `0 < L₀`, `2 ≤ N`, and `A, B` related by `toffoliMPU`,
applying `edgeMPU (blockQ₀ hL₀) (blockQ₁ hL₀) (blockΦ hL₀)` to `tensorBlockFin B L₀`
recovers `rotatePhysical (blockTint L₀ * blockKronFin L₀ ancEmbed) (tensorBlockFin A L₀)`
(`arXiv:2404.15883`, §6.3). -/
theorem mpo_toffoli_blockFin_mulVec {D_A D_B L₀ N : ℕ} [NeZero N] (hL₀ : 0 < L₀)
    (h2N : 2 ≤ N) {A : MPSTensor 2 D_A} {B : MPSTensor 4 D_B}
    (hB : ∀ M : ℕ, 0 < M → (mpv B : (Fin M → Fin 4) → ℂ) =
      mpv (actTensor toffoliMPU (rotatePhysical ancEmbed A))) :
    mpo (edgeMPU (blockQ₀ hL₀) (blockQ₁ hL₀) (blockΦ hL₀)) N *ᵥ
        mpv (tensorBlockFin B L₀) =
      mpv (rotatePhysical (blockTint L₀ * blockKronFin L₀ ancEmbed)
        (tensorBlockFin A L₀)) := by
  classical
  let Tblk : MPOTensor (4 ^ L₀) 2 := Kraus.reindexPhysical
    (Equiv.prodCongr (blockFinEquiv 4 L₀).symm (blockFinEquiv 4 L₀).symm)
    (toffoliMPU.blockOp L₀)
  have hTblk_eq (y z : Fin (4 ^ L₀)) (l r : Fin 2) : Tblk (y, z) l r =
      edgeMPU (blockQ₀ hL₀) (blockQ₁ hL₀) (blockΦ hL₀)
        (y, blockTintFlip L₀ z) l r := by
    have hmul_ite (p q : Prop) [Decidable p] [Decidable q] :
        (if p then (1 : ℂ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    have hstep : ∀ (k : ℕ) (hk : 0 < k) (s t : Fin k → Fin 4) (l r : Fin 2),
        (Kraus.evalWord toffoliMPU (List.ofFn fun i ↦ (s i, t i))) l r =
          if stepCond k hk s t l r then 1 else 0 := by
      intro k; induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro hk s t l r; cases k with
        | zero =>
          simp only [List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons, Kraus.evalWord_nil,
            Matrix.mul_one, toffoliMPU_apply]
          exact if_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun j hj ↦ by omega⟩,
            fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩ rfl rfl
        | succ k' =>
          rw [List.ofFn_succ', List.concat_eq_append, Kraus.evalWord_append, Kraus.evalWord_cons,
            Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_apply]
          simp_rw [ih (Nat.succ_pos k') (fun i ↦ s i.castSucc) (fun i ↦ t i.castSucc) l,
            toffoliMPU_apply]
          rw [Fintype.sum_eq_single (bit0 (t ⟨k', by omega⟩)) fun m hm ↦ by simp [stepCond, hm]]
          have hlast : (if bit0 (t ⟨k', by omega⟩) = 0 then t (Fin.last (k' + 1))
              else toffoliFlip (t (Fin.last (k' + 1)))) =
              nextBit (bit0 (t ⟨k', by omega⟩)) (t (Fin.last (k' + 1))) := by
            generalize bit0 (t ⟨k', by omega⟩) = a; generalize t (Fin.last (k' + 1)) = w
            fin_cases a <;> fin_cases w <;> rfl
          rw [hlast, hmul_ite]
          refine if_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2.1, fun j hj ↦ ?_⟩, fun hq ↦
            ⟨⟨rfl, hq.2.1, fun j hj ↦ hq.2.2 j.castSucc hj⟩,
              ⟨hq.1, by simpa using hq.2.2 (Fin.last (k' + 1)) (by simp)⟩⟩⟩ rfl rfl
          by_cases hjl : j.val < k' + 1; · exact h1.2.2 ⟨j.val, hjl⟩ hj
          · obtain rfl : j = Fin.last (k' + 1) := Fin.ext (show j.val = k' + 1 by omega)
            exact h2.2
    have hL : Tblk (y, z) l r = (Kraus.evalWord toffoliMPU (List.ofFn fun i ↦
          ((blockFinEquiv 4 L₀).symm y i, (blockFinEquiv 4 L₀).symm z i))) l r := by
      simp [Tblk, Kraus.reindexPhysical]
    rw [hL, hstep L₀ hL₀ _ _ l r, blockQ₀, blockQ₁, blockΦ,
      edgeMPU_diag_perm_apply (fun x ↦ blkX x ⟨L₀ - 1, by omega⟩) (blockΦFlip hL₀),
      blockTintFlip_x]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hr, h0, hgt⟩
      refine ⟨hr, (blockFinEquiv 4 L₀).symm.injective (funext fun j ↦ ?_)⟩
      by_cases hj : 0 < j.val
      · have hne0 : j ≠ ⟨0, hL₀⟩ := fun h ↦ by simp [h] at hj
        rw [hgt j hj]; fin_cases l <;> simp [blockΦFlip, blockTintFlip, hne0, hj]
      · have hj0 : j = ⟨0, hL₀⟩ := Fin.ext (show j.val = 0 by omega)
        subst hj0; rw [h0]; fin_cases l <;> simp [blockΦFlip, blockTintFlip]
    · rintro ⟨hr, hy⟩; refine ⟨hr, ?_, fun j hj ↦ ?_⟩
      · have hpt := congrFun (congrArg (blockFinEquiv 4 L₀).symm hy) ⟨0, hL₀⟩
        fin_cases l <;> simpa [blockΦFlip, blockTintFlip] using hpt
      · have hpt := congrFun (congrArg (blockFinEquiv 4 L₀).symm hy) j
        have hne0 : j ≠ ⟨0, hL₀⟩ := fun h ↦ by simp [h] at hj
        fin_cases l <;> simpa [blockΦFlip, blockTintFlip, hne0, hj] using hpt
  have hmpo_blk : mpo Tblk N =
      mpo (edgeMPU (blockQ₀ hL₀) (blockQ₁ hL₀) (blockΦ hL₀)) N *
        Matrix.piKronecker (fun _ : Fin N ↦ blockTint L₀) := by
    ext σ τ; rw [Matrix.mul_apply, Fintype.sum_eq_single (fun k ↦ blockTintFlip L₀ (τ k))
      fun ν hν ↦ by
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hν
        rw [Matrix.piKronecker_apply, Finset.prod_eq_zero (Finset.mem_univ k) (by simp [blockTint,
          hk]), mul_zero]]
    rw [Matrix.piKronecker_apply, Finset.prod_eq_one (fun k _ ↦ by simp [blockTint]), mul_one,
      mpo_apply_eq_sum_cyclic, mpo_apply_eq_sum_cyclic]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun k _ ↦ hTblk_eq _ _ _ _
  have hB_blk : (mpv (tensorBlockFin B L₀) : (Fin N → Fin (4 ^ L₀)) → ℂ) =
      mpo Tblk N *ᵥ
        mpv (rotatePhysical (blockKronFin L₀ ancEmbed) (tensorBlockFin A L₀)) := by
    let e := (Equiv.piCongrRight fun _ : Fin N ↦ (blockFinEquiv 4 L₀).symm).trans
      (Kraus.blockConfigEquiv (Fin 4) N L₀)
    have hT_re : mpo Tblk N = (mpo toffoliMPU (N * L₀)).submatrix e e := by
      simp only [Tblk, mpo_reindexPhysical_prodCongr, mpo_blockOp, Matrix.reindex_apply,
        Matrix.submatrix_submatrix]; rfl
    funext σ; have hB_pt := congrFun (hB (N * L₀) (Nat.mul_pos (NeZero.pos N) hL₀)) (e σ)
    rw [show (actTensor toffoliMPU (rotatePhysical ancEmbed A)).mpv (e σ) =
      (mpo toffoliMPU (N * L₀) *ᵥ mpv (rotatePhysical ancEmbed A)) (e σ) from
        congrFun (mpo_mulVec_mpv _ _ _).symm (e σ)] at hB_pt
    rw [mpv_tensorBlockFin B]; change mpv B (e σ) = _
    rw [hB_pt, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, hT_re]
    simp_rw [Matrix.submatrix_apply, ← tensorBlockFin_rotatePhysical, mpv_tensorBlockFin]
    exact (e.sum_comp (fun x ↦ mpo toffoliMPU (N * L₀) (e σ) x *
      mpv (rotatePhysical ancEmbed A) x)).symm
  have hU_herm : (mpo (edgeMPU (blockQ₀ hL₀) (blockQ₁ hL₀) (blockΦ hL₀)) N)ᴴ =
      mpo (edgeMPU (blockQ₀ hL₀) (blockQ₁ hL₀) (blockΦ hL₀)) N := by
    have hΦH := (block_onsite_comm_laws hL₀ 1).1
    have hQ0H : (blockQ₀ hL₀)ᴴ = blockQ₀ hL₀ := (blockEdgeData hL₀).hQ0H
    have hQ1H : (blockQ₁ hL₀)ᴴ = blockQ₁ hL₀ := (blockEdgeData hL₀).hQ1H
    have hC0 : blockΦ hL₀ * blockQ₀ hL₀ = blockQ₀ hL₀ * blockΦ hL₀ :=
      (blockEdgeData hL₀).hC0
    have hC1 : blockΦ hL₀ * blockQ₁ hL₀ = blockQ₁ hL₀ * blockΦ hL₀ :=
      (blockEdgeData hL₀).hC1
    ext σ τ; rw [Matrix.conjTranspose_apply, mpo_apply_eq_sum_cyclic, mpo_apply_eq_sum_cyclic,
      star_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [star_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [edgeMPU_apply, edgeMPU_apply]
    have hmH (a b : Fin 2) : ((if a = 0 then 1 else blockΦ hL₀) *
        (if b = 0 then blockQ₀ hL₀ else blockQ₁ hL₀))ᴴ =
        (if a = 0 then 1 else blockΦ hL₀) *
          (if b = 0 then blockQ₀ hL₀ else blockQ₁ hL₀) := by
      rw [Matrix.conjTranspose_mul]
      fin_cases a <;> fin_cases b <;> simp [hQ0H, hQ1H, hΦH, hC0, hC1]
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (hmH (l k) (l (k + 1))) (σ k)) (τ k)
  have hU_sq : mpo (edgeMPU (blockQ₀ hL₀) (blockQ₁ hL₀) (blockΦ hL₀)) N *
      mpo (edgeMPU (blockQ₀ hL₀) (blockQ₁ hL₀) (blockΦ hL₀)) N = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp
      (mpo_edgeMPU_mem_unitaryGroup h2N (blockEdgeData hL₀))
    rw [Matrix.star_eq_conjTranspose] at hu
    change (mpo (edgeMPU (blockQ₀ hL₀) (blockQ₁ hL₀) (blockΦ hL₀)) N)ᴴ * _ = 1 at hu
    rwa [hU_herm] at hu
  rw [hB_blk, hmpo_blk, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU_sq, Matrix.one_mul,
    mpv_rotatePhysical_eq_piKronecker_mulVec, mpv_rotatePhysical_eq_piKronecker_mulVec,
    Matrix.mulVec_mulVec, Matrix.piKronecker_mul]

/-- Explicit matrix action of the blocked `blockQ₀/Q₁/Z₀`-twisted `onsiteZ2SqBlock L₀`
operators on the image of `blockTint L₀ * blockKronFin L₀ ancEmbed` (`arXiv:2404.15883`,
§6.3). -/
theorem block_combined_intertwine_entry {L₀ : ℕ} (hL₀ : 0 < L₀)
    (g : Multiplicative (ZMod 2 × ZMod 2)) (i : Fin (4 ^ L₀)) (j : Fin (2 ^ L₀)) :
    let E := blockTint L₀ * blockKronFin L₀ ancEmbed
    (∀ k, E k j ≠ 0 → (onsiteZ2SqBlock L₀ g : Matrix _ _ ℂ) i k = if i = k then
        (∏ r : Fin L₀, if g.toAdd.1 = 0 then 1 else zSign ((blockFinEquiv 2 L₀).symm j r)) *
        (∏ r : Fin L₀, if hr : 0 < r.val then
          (if g.toAdd.2 = 0 then 1 else
            czSign ((blockFinEquiv 2 L₀).symm j ⟨r.val - 1, by omega⟩)
              ((blockFinEquiv 2 L₀).symm j r)) else 1) else 0) ∧
    (∀ k, E k j ≠ 0 →
      (blockQ₀ hL₀) k k =
        (if (blockFinEquiv 2 L₀).symm j ⟨L₀ - 1, by omega⟩ = 0 then 1 else 0) ∧
      (blockQ₁ hL₀) k k =
        (if (blockFinEquiv 2 L₀).symm j ⟨L₀ - 1, by omega⟩ = 1 then 1 else 0) ∧
      (blockZ₀ hL₀) k k = zSign ((blockFinEquiv 2 L₀).symm j ⟨0, hL₀⟩)) ∧
    (∃ y₀, ∀ k, E k j = if k = y₀ then 1 else 0) ∧
    (∀ k j', E k j ≠ 0 → E k j' ≠ 0 → j' = j) := by
  intro E
  let s₀ := blockFinEquiv 4 L₀ fun r ↦ mk4 ((blockFinEquiv 2 L₀).symm j r) 0
  let y₀ := blockTintFlip L₀ s₀
  have hE (k : Fin (4 ^ L₀)) : E k j = if k = y₀ then 1 else 0 := by
    rw [show E = blockTint L₀ * blockKronFin L₀ ancEmbed from rfl, Matrix.mul_apply,
      Fintype.sum_eq_single s₀ fun w hw ↦ by
        have h0 : blockKronFin L₀ ancEmbed w j = 0 := by
          simp only [blockKronFin, Matrix.piKronecker_apply, Matrix.submatrix_apply]
          obtain ⟨r, hr⟩ := Function.ne_iff.mp (show (blockFinEquiv 4 L₀).symm w ≠ fun r ↦
            mk4 ((blockFinEquiv 2 L₀).symm j r) 0 from fun h ↦ hw (by
              simpa [s₀] using congrArg (blockFinEquiv 4 L₀) h))
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [ancEmbed, hr])
        simp [h0]]
    simp [blockKronFin, ancEmbed, blockTint, s₀, y₀]
  have hy₀_x (r : Fin L₀) : blkX y₀ r = (blockFinEquiv 2 L₀).symm j r := by
    rw [show y₀ = blockTintFlip L₀ s₀ from rfl, blockTintFlip_x]; simp [blkX, s₀, bit0_mk4]
  have hy₀_b (r : Fin L₀) : bit1 ((blockFinEquiv 4 L₀).symm y₀ r) = if hr : 0 < r.val then
      (if (blockFinEquiv 2 L₀).symm j ⟨r.val - 1, by omega⟩ = 1 ∧
        (blockFinEquiv 2 L₀).symm j r = 1 then 1 else 0) else 0 := by
    simp only [y₀, blockTintFlip, s₀, Equiv.symm_apply_apply]
    by_cases hr : 0 < r.val <;> simp [hr, nextBit, bit0_mk4, bit1_mk4]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ⟨y₀, hE⟩, fun k j' h1 h2 ↦ ?_⟩
  · obtain rfl : k = y₀ := by by_contra hne; exact hk (by simp [hE k, hne])
    simp only [onsiteZ2SqBlock, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_apply]
    by_cases hiy : i = y₀
    · subst hiy; simp only [ite_true]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hx := hy₀_x r; dsimp only [blkX] at hx
      simp only [onsiteZ2SqDiag, hx, hy₀_b r]; congr 1
      by_cases hr : 0 < r.val
      · simp only [hr, dite_true]; by_cases hq : g.toAdd.2 = 0; · simp [hq]
        · simp only [hq, ite_false]
          generalize (blockFinEquiv 2 L₀).symm j ⟨r.val - 1, by omega⟩ = a
          generalize (blockFinEquiv 2 L₀).symm j r = b
          fin_cases a <;> fin_cases b <;> simp [czSign, zSign]
      · simp [hr, zSign]
    · simp [hiy]
  · obtain rfl : k = y₀ := by by_contra hne; exact hk (by simp [hE k, hne])
    simp [blockQ₀, blockQ₁, blockZ₀, hy₀_x]
  · have hIso : Eᴴ * E = 1 := by
      rw [show E = blockTint L₀ * blockKronFin L₀ ancEmbed from rfl, Matrix.conjTranspose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc (blockTint L₀)ᴴ, blockTint_isometry,
        Matrix.one_mul, blockKronFin, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv _ _ _ _ _,
        Matrix.piKronecker_const_isometry _ ancEmbed_isometry L₀,
        Matrix.submatrix_one_equiv]
    by_contra hne; have hz : (Eᴴ * E) j' j = 0 := by rw [hIso, Matrix.one_apply_ne hne]
    rw [Matrix.mul_apply, Fintype.sum_eq_single y₀ fun w hw ↦ by simp [hE w, hw]] at hz
    obtain rfl : k = y₀ := by by_contra h'; exact h1 (by simp [hE k, h'])
    simp only [hE y₀, ite_true, mul_one, Matrix.conjTranspose_apply, star_eq_zero] at hz
    exact h2 hz
end ControlledZGauging
