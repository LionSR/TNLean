/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.ManyBody.Sites.PlacedConfiguration
public import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# The printed gates for arbitrary physical blocking

The input circuit on `2k` original spins applies `u` on each unshifted pair
and `v` on the `k-1` internal shifted pairs. The output circuit applies `v`
on the middle pair and the identity on the `k-1` spins at each end.

Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1689--1700.

**Scope restriction (square supplied gates):** The supplied-form applications
start with both intermediate spaces equal to the original spin space.
Reduction from a general rectangular standard form is separate; see
`docs/paper-gaps/mpu_printed_blocking_square_scope.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators
open Matrix QuantumCircuit

namespace MPOTensor

/-- The window of `m` consecutive sites starting at site `p`. -/
def spinWindow (n p m : ℕ) (h : p + m ≤ n) : Fin m ↪ Fin n :=
  (Fin.natAddEmb p).trans (Fin.castLEEmb h)

/-- Place a two-spin matrix on consecutive original spins `p,p+1`.
Source: arXiv:1703.09188, the site labels in lines 1657--1733. -/
noncomputable def printedPairGate {d : ℕ} (n p : ℕ) (h : p + 2 ≤ n)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ManyBody.placeAlong (X := fun _ ↦ Fin d) (spinWindow n p 2 h)
    (Matrix.reindex (finTwoArrowEquiv (Fin d)).symm
      (finTwoArrowEquiv (Fin d)).symm A)

/-- The matrix entries of a placed pair gate keep every exterior spin fixed.
Source: arXiv:1703.09188, lines 1689--1700. -/
theorem printedPairGate_apply {d : ℕ} (n p : ℕ) (h : p + 2 ≤ n)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (x y : Fin n → Fin d) :
    printedPairGate n p h A x y =
      if ∀ i : Fin n, i.val < p ∨ p + 2 ≤ i.val → x i = y i then
        A (x ⟨p, by omega⟩, x ⟨p + 1, by omega⟩)
          (y ⟨p, by omega⟩, y ⟨p + 1, by omega⟩)
      else 0 := by
  have hc : (∀ v, (∀ u, spinWindow n p 2 h u ≠ v) → x v = y v) ↔
      ∀ i : Fin n, i.val < p ∨ p + 2 ≤ i.val → x i = y i := by
    constructor
    · intro hxy i hi
      apply hxy i
      intro j hj
      have hv := congrArg Fin.val hj
      change p + j.val = i.val at hv
      have := j.isLt
      rcases hi with hi | hi <;> omega
    · intro hxy i hi
      apply hxy i
      by_contra hout
      let j : Fin 2 := ⟨i.val - p, by omega⟩
      apply hi j
      apply Fin.ext
      change p + (i.val - p) = i.val
      omega
  rw [printedPairGate, ManyBody.placeAlong_apply]
  by_cases hxy : ∀ v, (∀ u, spinWindow n p 2 h u ≠ v) → x v = y v
  · rw [ite_eq_left hxy, ite_eq_left (hc.mp hxy)]
    rfl
  · rw [ite_eq_right hxy, ite_eq_right (mt hc.mpr hxy)]

/-- Placing a gate inside a consecutively placed interval adds the offsets.
Source: arXiv:1703.09188, the successive local placements in lines 1721--1729. -/
theorem printedPairGate_embed {d n m p q : ℕ} (hq : q + 2 ≤ m)
    (hp : p + q + 2 ≤ n) (f : Fin m → Fin n) (hf : Function.Injective f)
    (hpos : ∀ i, (f i).val = p + i.val)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d) ⟨f, hf⟩ (printedPairGate m q hq A) =
      printedPairGate n (p + q) hp A := by
  have hw : (spinWindow m q 2 hq).trans ⟨f, hf⟩ = spinWindow n (p + q) 2 hp := by
    refine Function.Embedding.ext fun i ↦ Fin.ext ?_
    change (f (spinWindow m q 2 hq i)).val = p + q + i.val
    rw [hpos]
    change p + (q + i.val) = p + q + i.val
    omega
  unfold printedPairGate
  rw [ManyBody.placeAlong_placeAlong, hw]

/-- Disjoint original-spin pairs carry commuting gates.
Source: arXiv:1703.09188, the disjoint layers in lines 1689--1733. -/
theorem printedPairGate_commute {d n p q : ℕ} (hp : p + 2 ≤ n) (hq : q + 2 ≤ n)
    (hdisj : p + 2 ≤ q ∨ q + 2 ≤ p)
    (A B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Commute (printedPairGate n p hp A) (printedPairGate n q hq B) := by
  refine ManyBody.commute_placeAlong_of_disjoint _ ?_ _ _
  rw [← Finset.disjoint_coe]
  simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨i, rfl⟩ ⟨j, hij⟩
  have hval := congrArg Fin.val hij
  change q + j.val = p + i.val at hval
  have hi := i.isLt
  have hj := j.isLt
  rcases hdisj with hdisj | hdisj <;> omega

/-- A unitary two-spin gate stays unitary when placed in a longer chain.
Source: arXiv:1703.09188, lines 1689--1700. -/
theorem printedPairGate_mem_unitaryGroup {d : ℕ} (n p : ℕ) (h : p + 2 ≤ n)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    printedPairGate n p h A ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ :=
  ManyBody.placeAlong_mem_unitaryGroup _
    (Matrix.reindex_mem_unitaryGroup (finTwoArrowEquiv (Fin d)).symm _ hA)

/-- Equal placement offsets give the same ordered product of pair gates.
Source: arXiv:1703.09188, the ordered finite layers in lines 1689--1733. -/
theorem printedPairGate_prod_congr {d n m : ℕ} {p q : Fin m → ℕ}
    {hp : ∀ j, p j + 2 ≤ n} {hq : ∀ j, q j + 2 ≤ n}
    (hpos : ∀ j, p j = q j)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (List.ofFn fun j ↦ printedPairGate n (p j) (hp j) A).prod =
      (List.ofFn fun j ↦ printedPairGate n (q j) (hq j) A).prod := by
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  congr 1
  exact hpos j

/-- The unshifted pair gates in cells `a,...,a+m-1` of a `2k`-spin chain.
Source: arXiv:1703.09188, lines 1692--1694 and 1721--1725. -/
noncomputable def printedCellLayer {d : ℕ} (k a m : ℕ) (h : a + m ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin (2 * k) → Fin d) (Fin (2 * k) → Fin d) ℂ :=
  (List.ofFn fun j : Fin m ↦
    printedPairGate (2 * k) (2 * (a + j.val)) (by have := j.isLt; omega) A).prod

/-- The shifted pair gates after cells `a,...,a+m-1` of a `2k`-spin chain.
Source: arXiv:1703.09188, lines 1692--1694 and 1721--1725. -/
noncomputable def printedLinkLayer {d : ℕ} (k a m : ℕ) (h : a + m + 1 ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin (2 * k) → Fin d) (Fin (2 * k) → Fin d) ℂ :=
  (List.ofFn fun j : Fin m ↦
    printedPairGate (2 * k) (2 * (a + j.val) + 1) (by have := j.isLt; omega) A).prod

/-- A cell layer with no gates is the identity. -/
@[simp] theorem printedCellLayer_zero {d : ℕ} (k a : ℕ) (h : a ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    printedCellLayer k a 0 (by omega) A = 1 := by
  simp [printedCellLayer]

/-- A shifted layer with no gates is the identity. -/
@[simp] theorem printedLinkLayer_zero {d : ℕ} (k a : ℕ) (h : a + 1 ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    printedLinkLayer k a 0 h A = 1 := by
  simp [printedLinkLayer]

/-- Split off the first unshifted gate in a consecutive cell layer.
Source: arXiv:1703.09188, the successive factors in lines 1721--1729. -/
theorem printedCellLayer_succ {d : ℕ} (k a m : ℕ) (h : a + (m + 1) ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    printedCellLayer k a (m + 1) h A =
      printedPairGate (2 * k) (2 * a) (by omega) A *
        printedCellLayer k (a + 1) m (by omega) A := by
  simp only [printedCellLayer, List.ofFn_succ, List.prod_cons]
  congr 1
  apply printedPairGate_prod_congr
  intro j
  simp only [Fin.val_succ]
  omega

/-- Split off the first shifted gate in a consecutive link layer.
Source: arXiv:1703.09188, the successive factors in lines 1721--1729. -/
theorem printedLinkLayer_succ {d : ℕ} (k a m : ℕ) (h : a + (m + 1) + 1 ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    printedLinkLayer k a (m + 1) h A =
      printedPairGate (2 * k) (2 * a + 1) (by omega) A *
        printedLinkLayer k (a + 1) m (by omega) A := by
  simp only [printedLinkLayer, List.ofFn_succ, List.prod_cons]
  congr 1
  apply printedPairGate_prod_congr
  intro j
  simp only [Fin.val_succ]
  omega

/-- Split off the last unshifted gate in a consecutive cell layer.
Source: arXiv:1703.09188, lines 1721--1729. -/
theorem printedCellLayer_succ_last {d : ℕ} (k a m : ℕ) (h : a + (m + 1) ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    printedCellLayer k a (m + 1) h A =
      printedCellLayer k a m (by omega) A *
        printedPairGate (2 * k) (2 * (a + m)) (by omega) A := by
  unfold printedCellLayer
  rw [List.ofFn_succ', List.prod_concat]
  rfl

/-- Split off the last shifted gate in a consecutive link layer.
Source: arXiv:1703.09188, lines 1721--1729. -/
theorem printedLinkLayer_succ_last {d : ℕ} (k a m : ℕ) (h : a + (m + 1) + 1 ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    printedLinkLayer k a (m + 1) h A =
      printedLinkLayer k a m (by omega) A *
        printedPairGate (2 * k) (2 * (a + m) + 1) (by omega) A := by
  unfold printedLinkLayer
  rw [List.ofFn_succ', List.prod_concat]
  rfl

/-- Consecutively embedding a cell layer translates all of its cells.
Source: arXiv:1703.09188, the arbitrary-blocking circuits, lines 1689--1698. -/
theorem printedCellLayer_embed {d k K a m b : ℕ} (h : a + m ≤ k)
    (hK : b + a + m ≤ K) (f : Fin (2 * k) → Fin (2 * K))
    (hf : Function.Injective f) (hpos : ∀ i, (f i).val = 2 * b + i.val)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d) ⟨f, hf⟩ (printedCellLayer k a m h A) =
      printedCellLayer K (b + a) m hK A := by
  unfold printedCellLayer
  rw [← ManyBody.placeAlongHom_apply, map_list_prod, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, ManyBody.placeAlongHom_apply]
  have hj := j.isLt
  convert printedPairGate_embed (p := 2 * b) (q := 2 * (a + j.val))
    (by omega) (by omega) f hf hpos A using 1
  congr 1
  omega

/-- Consecutively embedding a shifted layer translates all of its links.
Source: arXiv:1703.09188, the arbitrary-blocking circuits, lines 1689--1698. -/
theorem printedLinkLayer_embed {d k K a m b : ℕ} (h : a + m + 1 ≤ k)
    (hK : b + a + m + 1 ≤ K) (f : Fin (2 * k) → Fin (2 * K))
    (hf : Function.Injective f) (hpos : ∀ i, (f i).val = 2 * b + i.val)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d) ⟨f, hf⟩ (printedLinkLayer k a m h A) =
      printedLinkLayer K (b + a) m hK A := by
  unfold printedLinkLayer
  rw [← ManyBody.placeAlongHom_apply, map_list_prod, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, ManyBody.placeAlongHom_apply]
  have hj := j.isLt
  convert printedPairGate_embed (p := 2 * b) (q := 2 * (a + j.val) + 1)
    (by omega) (by omega) f hf hpos A using 1
  congr 1
  omega

/-- A pair gate commutes with a cell layer lying wholly to either side.
Source: arXiv:1703.09188, lines 1721--1729. -/
theorem printedPairGate_commute_cellLayer {d k a m p : ℕ}
    (hp : p + 2 ≤ 2 * k) (hl : a + m ≤ k)
    (hdisj : p + 2 ≤ 2 * a ∨ 2 * (a + m) ≤ p)
    (A B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Commute (printedPairGate (2 * k) p hp A) (printedCellLayer k a m hl B) := by
  apply Commute.list_prod_right
  intro C hC
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
  apply printedPairGate_commute
  have hj := j.isLt
  rcases hdisj with hdisj | hdisj
  · left; omega
  · right; omega

/-- A pair gate commutes with a shifted layer lying wholly to either side.
Source: arXiv:1703.09188, lines 1721--1729. -/
theorem printedPairGate_commute_linkLayer {d k a m p : ℕ}
    (hp : p + 2 ≤ 2 * k) (hl : a + m + 1 ≤ k)
    (hdisj : p + 2 ≤ 2 * a + 1 ∨ 2 * (a + m) + 1 ≤ p)
    (A B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Commute (printedPairGate (2 * k) p hp A) (printedLinkLayer k a m hl B) := by
  apply Commute.list_prod_right
  intro C hC
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
  apply printedPairGate_commute
  have hj := j.isLt
  rcases hdisj with hdisj | hdisj
  · left; omega
  · right; omega

/-- Placing a pair gate commutes with taking its adjoint. -/
@[simp] theorem printedPairGate_conjTranspose {d : ℕ} (n p : ℕ) (h : p + 2 ≤ n)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (printedPairGate n p h A)ᴴ = printedPairGate n p h Aᴴ := by
  rw [printedPairGate, ← ManyBody.placeAlong_conjTranspose]
  rfl

/-- Taking adjoints of a cell layer takes the adjoint of each disjoint gate.
Source: arXiv:1703.09188, lines 1721--1732. -/
theorem printedCellLayer_conjTranspose {d : ℕ} (k a m : ℕ) (h : a + m ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (printedCellLayer k a m h A)ᴴ = printedCellLayer k a m h Aᴴ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [printedCellLayer_succ_last, Matrix.conjTranspose_mul,
      printedPairGate_conjTranspose, ih (by omega), printedCellLayer_succ_last]
    exact (printedPairGate_commute_cellLayer (by omega) (by omega)
      (Or.inr (by omega)) Aᴴ Aᴴ).eq

/-- Taking adjoints of a shifted layer takes the adjoint of each disjoint gate.
Source: arXiv:1703.09188, lines 1721--1732. -/
theorem printedLinkLayer_conjTranspose {d : ℕ} (k a m : ℕ) (h : a + m + 1 ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (printedLinkLayer k a m h A)ᴴ = printedLinkLayer k a m h Aᴴ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [printedLinkLayer_succ_last, Matrix.conjTranspose_mul,
      printedPairGate_conjTranspose, ih (by omega), printedLinkLayer_succ_last]
    exact (printedPairGate_commute_linkLayer (by omega) (by omega)
      (Or.inr (by omega)) Aᴴ Aᴴ).eq

/-- A consecutive unshifted layer of unitary gates is unitary.
Source: arXiv:1703.09188, lines 1692--1694. -/
theorem printedCellLayer_mem_unitaryGroup {d : ℕ} (k a m : ℕ) (h : a + m ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    printedCellLayer k a m h A ∈ Matrix.unitaryGroup (Fin (2 * k) → Fin d) ℂ := by
  apply Submonoid.list_prod_mem
  intro C hC
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
  exact printedPairGate_mem_unitaryGroup _ _ _ A hA

/-- A consecutive shifted layer of unitary gates is unitary.
Source: arXiv:1703.09188, lines 1692--1694. -/
theorem printedLinkLayer_mem_unitaryGroup {d : ℕ} (k a m : ℕ) (h : a + m + 1 ≤ k)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    printedLinkLayer k a m h A ∈ Matrix.unitaryGroup (Fin (2 * k) → Fin d) ℂ := by
  apply Submonoid.list_prod_mem
  intro C hC
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC
  exact printedPairGate_mem_unitaryGroup _ _ _ A hA

/-- The printed input circuit `u^(k)` on the ordered `2k` original spins.
Source: arXiv:1703.09188, lines 1689--1694. -/
noncomputable def printedInputCircuit {d : ℕ} (k : ℕ) (hk : 0 < k)
    (u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin (2 * k) → Fin d) (Fin (2 * k) → Fin d) ℂ :=
  printedLinkLayer k 0 (k - 1) (by omega) v * printedCellLayer k 0 k (by omega) u

/-- The printed output circuit `v^(k)` on the middle original-spin pair.
Source: arXiv:1703.09188, lines 1695--1698. -/
noncomputable def printedOutputCircuit {d : ℕ} (k : ℕ) (hk : 0 < k)
    (v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin (2 * k) → Fin d) (Fin (2 * k) → Fin d) ℂ :=
  printedPairGate (2 * k) (k - 1) (by omega) v

/-- The literal arbitrary-blocking circuits are unitary when `u,v` are unitary.
Source: arXiv:1703.09188, lines 1689--1698. -/
theorem printedBlockingCircuits_mem_unitaryGroup {d : ℕ} (k : ℕ) (hk : 0 < k)
    (u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hv : v ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    printedInputCircuit k hk u v ∈ Matrix.unitaryGroup (Fin (2 * k) → Fin d) ℂ ∧
      printedOutputCircuit k hk v ∈ Matrix.unitaryGroup (Fin (2 * k) → Fin d) ℂ := by
  exact ⟨Submonoid.mul_mem _ (printedLinkLayer_mem_unitaryGroup _ _ _ _ v hv)
    (printedCellLayer_mem_unitaryGroup _ _ _ _ u hu),
    printedPairGate_mem_unitaryGroup _ _ _ v hv⟩

/-- Appending one original cell adds its unshifted gate on the right and
its connecting shifted gate on the left of the embedded old input circuit.
Source: arXiv:1703.09188, the printed input gate, lines 1689--1694. -/
theorem printedInputCircuit_succ {d : ℕ} (k : ℕ) (hk : 0 < k)
    (f : Fin (2 * k) → Fin (2 * (k + 1))) (hf : Function.Injective f)
    (hpos : ∀ i, (f i).val = i.val)
    (u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    printedInputCircuit (k + 1) (by omega) u v =
      printedPairGate (2 * (k + 1)) (2 * k - 1) (by omega) v *
        ManyBody.placeAlong (X := fun _ ↦ Fin d) ⟨f, hf⟩ (printedInputCircuit k hk u v) *
        printedPairGate (2 * (k + 1)) (2 * k) (by omega) u := by
  have hc := printedCellLayer_embed (b := 0) (a := 0) (m := k)
    (by omega) (by omega) f hf (by simpa using hpos) u
  have hv := printedLinkLayer_embed (b := 0) (a := 0) (m := k - 1)
    (by omega) (by omega) f hf (by simpa using hpos) v
  have hlink : printedLinkLayer (k + 1) 0 k (by omega) v =
      printedLinkLayer (k + 1) 0 (k - 1) (by omega) v *
        printedPairGate (2 * (k + 1)) (2 * k - 1) (by omega) v := by
    convert printedLinkLayer_succ_last (k + 1) 0 (k - 1) (by omega) v using 1 <;>
      congr 1
    all_goals congr 1
    all_goals omega
  have hcomm := printedPairGate_commute_linkLayer
    (k := k + 1) (p := 2 * k - 1) (a := 0) (m := k - 1)
    (by omega) (by omega) (Or.inr (by omega)) v v
  unfold printedInputCircuit
  rw [ManyBody.placeAlong_mul, hc, hv]
  have hlinks : printedLinkLayer (k + 1) 0 (k + 1 - 1) (by omega) v =
      printedLinkLayer (k + 1) 0 k (by omega) v := by congr 1
  rw [hlinks, hlink, printedCellLayer_succ_last, ← hcomm.eq]
  simp only [Matrix.mul_assoc]
  congr
  omega

private theorem consecutive_pair_product_apply {d n p m : ℕ} (hp : p + 2 * m ≤ n)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (x y : Fin n → Fin d) :
    (List.ofFn fun j : Fin m ↦ printedPairGate n (p + 2 * j.val)
      (by have := j.isLt; omega) A).prod x y =
      if ∀ i : Fin n, i.val < p ∨ p + 2 * m ≤ i.val → x i = y i then
        ∏ j : Fin m, A (x ⟨p + 2 * j.val, by have := j.isLt; omega⟩,
          x ⟨p + 2 * j.val + 1, by have := j.isLt; omega⟩)
          (y ⟨p + 2 * j.val, by have := j.isLt; omega⟩,
            y ⟨p + 2 * j.val + 1, by have := j.isLt; omega⟩)
      else 0 := by
  let e (j : Fin m) (t : Fin 2) : Fin n :=
    ⟨p + 2 * j.val + t.val, by have := j.isLt; have := t.isLt; omega⟩
  have he (j : Fin m) : Function.Injective (e j) := fun t t' htt ↦ by
    have h := congrArg Fin.val htt
    dsimp only [e] at h
    exact Fin.ext (by omega)
  have hd (j j' : Fin m) (hne : j ≠ j') : Disjoint (Set.range (e j)) (Set.range (e j')) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t, rfl⟩ ⟨t', hh⟩
    have h := congrArg Fin.val hh
    dsimp only [e] at h
    have := t.isLt
    have := t'.isLt
    exact hne (Fin.ext (by omega))
  let B := Matrix.reindex (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm A
  have hg (j : Fin m) : printedPairGate n (p + 2 * j.val) (by have := j.isLt; omega) A =
      ManyBody.placeAlong (X := fun _ ↦ Fin d) ⟨e j, he j⟩ B := rfl
  have hc : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      (Function.onFun Commute fun j ↦
        ManyBody.placeAlong (X := fun _ ↦ Fin d) ⟨e j, he j⟩ B) :=
    fun j _ j' _ hne ↦ ManyBody.commute_placeAlong_of_disjoint _
      (by rw [← Finset.disjoint_coe]; simpa using hd j j' hne) _ _
  have hprod : (List.ofFn fun j : Fin m ↦
        ManyBody.placeAlong (X := fun _ ↦ Fin d) ⟨e j, he j⟩ B).prod =
      Finset.univ.noncommProd
        (fun j ↦ ManyBody.placeAlong (X := fun _ ↦ Fin d) ⟨e j, he j⟩ B) hc := by
    have hc' : ((List.finRange m).toFinset : Set (Fin m)).Pairwise
        (Function.onFun Commute fun j ↦
          ManyBody.placeAlong (X := fun _ ↦ Fin d) ⟨e j, he j⟩ B) := by
      simpa only [List.toFinset_finRange] using hc
    simpa only [List.toFinset_finRange, List.ofFn_eq_map] using
      (Finset.noncommProd_toFinset (List.finRange m) _ hc' (List.nodup_finRange m)).symm
  simp_rw [hg]
  rw [hprod, noncommProd_placeAlong_apply e he (fun _ ↦ B) _ (fun j _ j' _ hne ↦ hd j j' hne)]
  have hout : (∀ i : Fin n, (∀ j ∈ (Finset.univ : Finset (Fin m)), ∀ t, e j t ≠ i) →
      x i = y i) ↔ ∀ i : Fin n, i.val < p ∨ p + 2 * m ≤ i.val → x i = y i := by
    constructor
    · intro h i hi
      refine h i fun j _ t ht ↦ ?_
      have hval := congrArg Fin.val ht
      dsimp only [e] at hval
      have := j.isLt; have := t.isLt
      rcases hi with hi | hi <;> omega
    · intro h i hi
      apply h i
      by_contra hnot
      have hr : p ≤ i.val ∧ i.val < p + 2 * m := by omega
      exact hi ⟨(i.val - p) / 2, by omega⟩ (Finset.mem_univ _) ⟨(i.val - p) % 2, by omega⟩
        (Fin.ext (by dsimp only [e]; omega))
  by_cases hx : ∀ i : Fin n, (∀ j ∈ (Finset.univ : Finset (Fin m)), ∀ t, e j t ≠ i) →
      x i = y i
  · rw [ite_eq_left hx, ite_eq_left (hout.mp hx)]
    exact Finset.prod_congr rfl fun _ _ ↦ rfl
  · rw [ite_eq_right hx, ite_eq_right (fun h ↦ hx (hout.mpr h))]

/-- The fully covering unshifted layer is the tensor product of its pair
entries, in original-spin order. Source: arXiv:1703.09188, lines 1689--1694. -/
theorem printedCellLayer_full_apply {d k : ℕ}
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (x y : Fin (2 * k) → Fin d) :
    printedCellLayer k 0 k (by omega) A x y =
      ∏ j : Fin k, A (x ⟨2 * j.val, by have := j.isLt; omega⟩,
        x ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
        (y ⟨2 * j.val, by have := j.isLt; omega⟩,
          y ⟨2 * j.val + 1, by have := j.isLt; omega⟩) := by
  have hcov : ∀ i : Fin (2 * k), i.val < 0 ∨ 0 + 2 * k ≤ i.val → x i = y i :=
    fun i hi ↦ by have := i.isLt; omega
  have h := consecutive_pair_product_apply (n := 2 * k) (p := 0) (m := k) (by omega) A x y
  rw [ite_eq_left hcov] at h
  have hl : printedCellLayer k 0 k (by omega) A =
      (List.ofFn fun j : Fin k ↦ printedPairGate (2 * k) (0 + 2 * j.val)
        (by have := j.isLt; omega) A).prod := by
    unfold printedCellLayer
    exact printedPairGate_prod_congr (fun j ↦ by omega) A
  rw [hl, h]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp only [Nat.zero_add]

/-- The internal shifted layer fixes the first and last original spins;
its remaining entries are the product of the shifted pair entries.
Source: arXiv:1703.09188, lines 1689--1694. -/
theorem printedLinkLayer_full_apply {d k : ℕ}
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (x y : Fin (2 * (k + 1)) → Fin d) :
    printedLinkLayer (k + 1) 0 k (by omega) A x y =
      if x ⟨0, by omega⟩ = y ⟨0, by omega⟩ ∧
          x ⟨2 * k + 1, by omega⟩ = y ⟨2 * k + 1, by omega⟩ then
        ∏ j : Fin k, A (x ⟨2 * j.val + 1, by have := j.isLt; omega⟩,
          x ⟨2 * j.val + 2, by have := j.isLt; omega⟩)
          (y ⟨2 * j.val + 1, by have := j.isLt; omega⟩,
            y ⟨2 * j.val + 2, by have := j.isLt; omega⟩)
      else 0 := by
  have hout : (∀ i : Fin (2 * (k + 1)), i.val < 1 ∨ 1 + 2 * k ≤ i.val → x i = y i) ↔
      x ⟨0, by omega⟩ = y ⟨0, by omega⟩ ∧
        x ⟨2 * k + 1, by omega⟩ = y ⟨2 * k + 1, by omega⟩ := by
    constructor
    · intro h
      exact ⟨h ⟨0, by omega⟩ (Or.inl (by change 0 < 1; omega)),
        h ⟨2 * k + 1, by omega⟩ (Or.inr (by change 1 + 2 * k ≤ 2 * k + 1; omega))⟩
    · rintro ⟨hfirst, hlast⟩ i hi
      have := i.isLt
      rcases hi with hi | hi
      · simpa only [show i = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)] using hfirst
      · simpa only [show i = ⟨2 * k + 1, by omega⟩ from Fin.ext (by dsimp; omega)] using hlast
  have h := consecutive_pair_product_apply (n := 2 * (k + 1)) (p := 1) (m := k) (by omega) A x y
  simp only [hout] at h
  have hl : printedLinkLayer (k + 1) 0 k (by omega) A =
      (List.ofFn fun j : Fin k ↦ printedPairGate (2 * (k + 1)) (1 + 2 * j.val)
        (by have := j.isLt; omega) A).prod := by
    unfold printedLinkLayer
    exact printedPairGate_prod_congr (fun j ↦ by omega) A
  rw [hl, h]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by simp only [show 1 + 2 * j.val = 2 * j.val + 1 by omega]

end MPOTensor
