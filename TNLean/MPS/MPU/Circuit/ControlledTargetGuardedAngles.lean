/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetAngles
import QICLean.Circuit.Protocol.ZeroRegister.GateCount

/-!
# Target gates controlled by signed words and pivot tests

A guard is a conjunction of literals, each of which specifies a control
bit and its polarity. The unitary selected by a guard is supported on
the target sites and the bits read by the guard. Applying this bound to
each binary weight synthesizes the Givens product from two signed phase
words and an unsigned mixing word.

The full guard is used to select the row pair in Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit

namespace MPUCircuit

variable {T C : Type} [Fintype T] [Fintype C] [DecidableEq T] [DecidableEq C]

/-- A controlled target operator is unitary when every target block is unitary. -/
theorem targetByControlWord_mem_unitaryGroup
    (V : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ)
    (hV : ∀ c, V c ∈ unitaryGroup _ ℂ) :
    targetByControlWord V ∈ unitaryGroup _ ℂ := by
  apply reindex_mem_unitaryGroup
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul, ← blockDiagonal_one]
  congr 1
  funext c
  exact mem_unitaryGroup_iff.mp (hV c)

private theorem targetByControlWord_mem_supportedOperators
    (s : Finset C) (V : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ)
    (hV : ∀ c d, (∀ j ∈ s, c j = d j) → V c = V d) :
    targetByControlWord V ∈ supportedOperators (fun _ : T ⊕ C ↦ Bool)
      (Finset.univ.disjSum s) := by
  let S : Finset (T ⊕ C) := Finset.univ.disjSum s
  have hleft (i : T) : Sum.inl i ∈ S := by simp [S]
  have hright (j : C) : Sum.inr j ∈ S ↔ j ∈ s := by simp [S]
  apply mem_supportedOperators_iff.mpr
  constructor
  · intro x y hin
    obtain ⟨i, hi, hne⟩ := hin
    rw [targetByControlWord_apply]
    apply ite_eq_right
    intro h
    cases i with
    | inl i => exact hi (hleft i)
    | inr i => exact hne (congrFun h i)
  · intro x y x' y' hx hy hxy hxy'
    have hX : (fun i : T ↦ x (.inl i)) = (fun i : T ↦ x' (.inl i)) :=
      funext fun i ↦ hx _ (hleft i)
    have hY : (fun i : T ↦ y (.inl i)) = (fun i : T ↦ y' (.inl i)) :=
      funext fun i ↦ hy _ (hleft i)
    have hc : V (fun j ↦ x (.inr j)) = V (fun j ↦ x' (.inr j)) :=
      hV _ _ fun j hj ↦ hx _ ((hright j).mpr hj)
    have hctrl : ((fun j : C ↦ x (.inr j)) = fun j ↦ y (.inr j)) ↔
        ((fun j : C ↦ x' (.inr j)) = fun j ↦ y' (.inr j)) := by
      constructor
      · intro h
        funext j
        by_cases hj : j ∈ s
        · exact (hx _ ((hright j).mpr hj)).symm.trans
            ((congrFun h j).trans (hy _ ((hright j).mpr hj)))
        · exact hxy' _ (mt (hright j).mp hj)
      · intro h
        funext j
        by_cases hj : j ∈ s
        · exact (hx _ ((hright j).mpr hj)).trans
            ((congrFun h j).trans (hy _ ((hright j).mpr hj)).symm)
        · exact hxy _ (mt (hright j).mp hj)
    rw [targetByControlWord_apply, targetByControlWord_apply, hX, hY, hc]
    exact if_congr hctrl rfl rfl

/-- Synthesis of a controlled target operation whose target matrix reads
only the control bits in `s`. For fixed target dimension and at most
a fixed number of read bits the gate bound is independent of the
remaining control register. -/
theorem isGateProduct_targetByControlWord_of_reads [Nonempty T] (s : Finset C)
    (V : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ)
    (hV : ∀ c, V c ∈ unitaryGroup _ ℂ)
    (hreads : ∀ c d, (∀ j ∈ s, c j = d j) → V c = V d) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      (6 * (2 ^ (Fintype.card T + s.card) : ℕ) ^ 4) (targetByControlWord V) := by
  let D : Finset (T ⊕ C) := Finset.univ.disjSum s
  have hne : D.Nonempty := ⟨.inl (Classical.choice ‹Nonempty T›), by simp [D]⟩
  refine (IsGateProduct.sitesAndPairs_of_mem_supportedOperators (X := fun _ ↦ Bool) 1 1 hne
    (targetByControlWord_mem_unitaryGroup V hV)
    (targetByControlWord_mem_supportedOperators s V hreads)).mono ?_
  rw [mul_one]
  simpa only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    D, Finset.card_disjSum] using
    (unitaryGateCount_le (X := fun _ : ↥D ↦ Bool)
      (fun _ ↦ show 2 ≤ Fintype.card Bool by simp))

/-- The selected value of a literal specifying a qubit and a polarity. -/
def literalValue (c : C → Bool) (lit : C × Bool) : Bool := c lit.1 == lit.2

/-- A conjunction of control literals is true when every specified bit
has its specified value. -/
def guardValue (c : C → Bool) (g : List (C × Bool)) : Bool :=
  g.all (literalValue c)

omit [Fintype C] in
private theorem guardValue_eq_of_reads (g : List (C × Bool)) (c d : C → Bool)
    (h : ∀ b ∈ (g.map Prod.fst).toFinset, c b = d b) :
    guardValue c g = guardValue d g := by
  induction g with
  | nil => rfl
  | cons p g ih =>
    have hp : c p.1 = d p.1 := h _ (by simp)
    have hg : ∀ b ∈ (g.map Prod.fst).toFinset, c b = d b :=
      fun b hb ↦ h b (by simpa only [List.map_cons, List.toFinset_cons] using
        Finset.mem_insert_of_mem hb)
    simp only [guardValue, List.all_cons, literalValue, hp]
    exact congrArg ((d p.1 == p.2) && ·) (ih hg)

/-- The target unitary is selected by a conjunction of literals.
Repeated sites count at most once in the support, and arbitrary
polarities are allowed. -/
theorem isGateProduct_targetByControlWord_guard [Nonempty T] (g : List (C × Bool))
    {U : Matrix (T → Bool) (T → Bool) ℂ} (hU : U ∈ unitaryGroup _ ℂ) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      (6 * (2 ^ (Fintype.card T + g.length) : ℕ) ^ 4)
      (targetByControlWord (fun c ↦ if guardValue c g then U else 1)) := by
  let s := (g.map Prod.fst).toFinset
  refine (isGateProduct_targetByControlWord_of_reads s (fun c ↦ if guardValue c g then U else 1)
    (by intro c; split <;> first | exact hU | exact one_mem _)
    (fun c d hc ↦ by rw [guardValue_eq_of_reads g c d hc])).mono ?_
  have hcard : s.card ≤ g.length := (List.toFinset_card_le _).trans (by rw [List.length_map])
  gcongr

/-- The selected angle from a list of weights, each guarded by a list
of literals. -/
def guardedAngle (l : List (List (C × Bool) × ℝ)) (c : C → Bool) : ℝ :=
  (l.map fun (g, θ) ↦ if guardValue c g then θ else 0).sum

private theorem targetByControlWord_guard_list
    (l : List (List (C × Bool) × Matrix (T → Bool) (T → Bool) ℂ)) :
    targetByControlWord (fun c ↦ (l.map fun (g, U) ↦ if guardValue c g then U else 1).prod) =
      (l.map fun (g, U) ↦ targetByControlWord (fun c ↦ if guardValue c g then U else 1)).prod := by
  induction l with
  | nil => simpa only [List.map_nil, List.prod_nil] using targetByControlWord_one
  | cons p l ih =>
    rcases p with ⟨g, U⟩
    simp only [List.map_cons, List.prod_cons]
    rw [← ih, targetByControlWord_mul]

private theorem isGateProduct_targetByControlWord_guard_list [Nonempty T]
    (l : List (List (C × Bool) × Matrix (T → Bool) (T → Bool) ℂ)) (k : ℕ)
    (hl : ∀ p ∈ l, p.1.length ≤ k ∧ p.2 ∈ unitaryGroup _ ℂ) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      (l.length * (6 * (2 ^ (Fintype.card T + k) : ℕ) ^ 4))
      (targetByControlWord
        (fun c ↦ (l.map fun (g, U) ↦ if guardValue c g then U else 1).prod)) := by
  rw [targetByControlWord_guard_list]
  have h := IsGateProduct.list_prod (X := fun _ : T ⊕ C ↦ Bool)
    (K := 6 * (2 ^ (Fintype.card T + k) : ℕ) ^ 4)
    (Γ := Geometry.sitesAndPairs (T ⊕ C) 1 1)
    (l.map fun (g, U) ↦ targetByControlWord (fun c ↦ if guardValue c g then U else 1))
    (fun V hV ↦ by
      obtain ⟨⟨g, U⟩, hp, rfl⟩ := List.mem_map.mp hV
      obtain ⟨hlen, hu⟩ := hl (g, U) hp
      refine (isGateProduct_targetByControlWord_guard g hu).mono ?_
      gcongr)
  simpa only [List.length_map] using h

omit [Fintype C] [DecidableEq C] in
private theorem guardedAngle_eq_prod (l : List (List (C × Bool) × ℝ))
    (R : ℝ → Matrix (T → Bool) (T → Bool) ℂ) (hzero : R 0 = 1)
    (hadd : ∀ u v, R (u + v) = R u * R v) (c : C → Bool) :
    (l.map fun (g, θ) ↦ if guardValue c g then R θ else 1).prod = R (guardedAngle l c) := by
  induction l with
  | nil => simp [guardedAngle, hzero]
  | cons p l ih =>
    rcases p with ⟨g, θ⟩
    simp only [guardedAngle, List.map_cons, List.prod_cons, List.sum_cons, hadd]
    rw [ih]
    cases guardValue c g <;> simp [hzero, guardedAngle]

/-- An additive family of target gates can be selected by a sum of
weights guarded by bounded-length lists of literals. -/
theorem isGateProduct_targetByControlWord_guardedAngle [Nonempty T]
    (l : List (List (C × Bool) × ℝ)) (k : ℕ)
    (hl : ∀ p ∈ l, p.1.length ≤ k)
    (R : ℝ → Matrix (T → Bool) (T → Bool) ℂ) (hzero : R 0 = 1)
    (hadd : ∀ u v, R (u + v) = R u * R v) (hR : ∀ θ, R θ ∈ unitaryGroup _ ℂ) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      (l.length * (6 * (2 ^ (Fintype.card T + k) : ℕ) ^ 4))
      (targetByControlWord (fun c ↦ R (guardedAngle l c))) := by
  have h := isGateProduct_targetByControlWord_guard_list
    (l.map fun (g, θ) ↦ (g, R θ)) k (fun p hp ↦ by
      obtain ⟨⟨g, θ⟩, hg, rfl⟩ := List.mem_map.mp hp
      exact ⟨hl (g, θ) hg, hR _⟩)
  simpa only [List.length_map, List.map_map, Function.comp_def, guardedAngle_eq_prod l R hzero hadd]
    using h

omit [Fintype C] [DecidableEq C] in
private theorem guardedAngle_append (l m : List (List (C × Bool) × ℝ)) (c : C → Bool) :
    guardedAngle (l ++ m) c = guardedAngle l c + guardedAngle m c := by
  simp only [guardedAngle, List.map_append, List.sum_append]

/-- Read little-endian bit literals from a control word. -/
def literalWord (l : List (C × Bool)) (c : C → Bool) : BitVec l.length :=
  (BitVec.ofBoolListLE (l.map (literalValue c))).cast (List.length_map _)

omit [Fintype C] [DecidableEq C] in
private theorem literalWord_cons_toNat (b : C × Bool) (l : List (C × Bool)) (c : C → Bool) :
    (literalWord (b :: l) c).toNat = 2 * (literalWord l c).toNat + (literalValue c b).toNat := by
  simp only [literalWord, BitVec.toNat_cast]
  change (BitVec.concat (BitVec.ofBoolListLE (l.map (literalValue c)))
    (literalValue c b)).toNat = _
  rw [BitVec.toNat_concat, Nat.mul_comm]

/-- Each magnitude bit receives its place value, and the same outer
guard is attached to every term. -/
def wordAngleTerms (g : List (C × Bool)) (d : ℝ) :
    List (C × Bool) → List (List (C × Bool) × ℝ)
  | [] => []
  | b :: l => (b :: g, d) :: wordAngleTerms g (2 * d) l

/-- A signed magnitude word uses two lists of the same bit weights,
with opposite signs and disjoint guards on the sign bit. -/
def signedWordAngleTerms (g : List (C × Bool)) (d : ℝ) (s : C × Bool) (l : List (C × Bool)) :
    List (List (C × Bool) × ℝ) :=
  wordAngleTerms ((s.1, !s.2) :: g) d l ++ wordAngleTerms (s :: g) (-d) l

omit [Fintype C] [DecidableEq C] in
private theorem guardValue_cons (c : C → Bool) (b : C × Bool) (g : List (C × Bool)) :
    guardValue c (b :: g) = (literalValue c b && guardValue c g) := rfl

omit [Fintype C] [DecidableEq C] in
private theorem literalValue_negate (c : C → Bool) (b : C × Bool) :
    literalValue c (b.1, !b.2) = !literalValue c b := by
  rcases b with ⟨b, s⟩
  cases hs : c b <;> cases s <;> simp [literalValue, hs]

omit [Fintype C] [DecidableEq C] in
/-- The weighted literals decode exactly the unsigned little-endian
word times its least significant weight. -/
theorem guardedAngle_wordAngleTerms (g : List (C × Bool)) (d : ℝ) (l : List (C × Bool))
    (c : C → Bool) :
    guardedAngle (wordAngleTerms g d l) c =
      if guardValue c g then d * ((literalWord l c).toNat : ℝ) else 0 := by
  induction l generalizing d with
  | nil =>
    change 0 = if guardValue c g then d * ((0 : ℕ) : ℝ) else 0
    simp
  | cons b l ih =>
    unfold wordAngleTerms
    change (if guardValue c (b :: g) then d else 0) +
      guardedAngle (wordAngleTerms g (2 * d) l) c = _
    rw [ih, guardValue_cons, literalWord_cons_toNat]
    cases guardValue c g <;> cases literalValue c b <;> simp <;> ring

omit [Fintype C] [DecidableEq C] in
/-- The two sign guards decode the corresponding signed magnitude
with no dependence on the choice of sign at zero. -/
theorem guardedAngle_signedWordAngleTerms (g : List (C × Bool)) (d : ℝ)
    (s : C × Bool) (l : List (C × Bool)) (c : C → Bool) :
    guardedAngle (signedWordAngleTerms g d s l) c =
      if guardValue c g then
        (if literalValue c s then -d else d) * ((literalWord l c).toNat : ℝ)
      else 0 := by
  rw [signedWordAngleTerms, guardedAngle_append, guardedAngle_wordAngleTerms,
    guardedAngle_wordAngleTerms, guardValue_cons, guardValue_cons, literalValue_negate]
  cases guardValue c g <;> cases literalValue c s <;> simp

omit [Fintype C] [DecidableEq C] in
private theorem wordAngleTerms_length (g : List (C × Bool)) (d : ℝ) (l : List (C × Bool)) :
    (wordAngleTerms g d l).length = l.length := by
  induction l generalizing d with
  | nil => rfl
  | cons b l ih => simp only [wordAngleTerms, List.length_cons, ih]

omit [Fintype C] [DecidableEq C] in
private theorem wordAngleTerms_guard_length (g : List (C × Bool)) (d : ℝ) (l : List (C × Bool))
    (p : List (C × Bool) × ℝ) (hp : p ∈ wordAngleTerms g d l) :
    p.1.length = g.length + 1 := by
  induction l generalizing d with
  | nil => simp [wordAngleTerms] at hp
  | cons b l ih =>
    simp only [wordAngleTerms, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih _ hp

omit [Fintype C] [DecidableEq C] in
private theorem signedWordAngleTerms_length (g : List (C × Bool)) (d : ℝ) (s : C × Bool)
    (l : List (C × Bool)) :
    (signedWordAngleTerms g d s l).length = 2 * l.length := by
  simp [signedWordAngleTerms, wordAngleTerms_length, two_mul]

omit [Fintype C] [DecidableEq C] in
private theorem signedWordAngleTerms_guard_length (g : List (C × Bool)) (d : ℝ)
    (s : C × Bool) (l : List (C × Bool)) (p : List (C × Bool) × ℝ)
    (hp : p ∈ signedWordAngleTerms g d s l) :
    p.1.length = g.length + 2 := by
  simp only [signedWordAngleTerms, List.mem_append] at hp
  rcases hp with hp | hp
  · exact wordAngleTerms_guard_length _ _ _ _ hp
  · exact wordAngleTerms_guard_length _ _ _ _ hp

/-- Decode a signed word whose least significant weight is `d`. -/
def signedLiteralAngle (d : ℝ) (s : C × Bool) (l : List (C × Bool)) (c : C → Bool) : ℝ :=
  (if literalValue c s then -d else d) * ((literalWord l c).toNat : ℝ)

omit [Fintype C] [DecidableEq C] in
private theorem signedLiteralAngle_scale (k d : ℝ) (s : C × Bool)
    (l : List (C × Bool)) (c : C → Bool) :
    signedLiteralAngle (k * d) s l c = k * signedLiteralAngle d s l c := by
  unfold signedLiteralAngle
  split_ifs <;> ring

/-- Compile a phase on one target basis state from the magnitude and
sign of a binary angle. Each term reads the sign and one magnitude bit. -/
theorem isGateProduct_targetBasisPhaseWord [Nonempty T] (a : T → Bool) (d : ℝ)
    (s : C × Bool) (l : List (C × Bool)) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      ((2 * l.length) * (6 * (2 ^ (Fintype.card T + 2) : ℕ) ^ 4))
      (targetByControlWord (fun c ↦ targetBasisPhase a (signedLiteralAngle d s l c))) := by
  let terms := signedWordAngleTerms [] d s l
  have hlen : terms.length = 2 * l.length := signedWordAngleTerms_length [] d s l
  have hguards (t) (ht : t ∈ terms) : t.1.length ≤ 2 :=
    (signedWordAngleTerms_guard_length [] d s l t ht).le
  have hdecode (c : C → Bool) : guardedAngle terms c = signedLiteralAngle d s l c := by
    rw [show terms = signedWordAngleTerms [] d s l from rfl, guardedAngle_signedWordAngleTerms]
    rfl
  simpa only [hlen, hdecode] using
    isGateProduct_targetByControlWord_guardedAngle terms 2 hguards (targetBasisPhase a)
      (targetBasisPhase_zero a) (targetBasisPhase_add a) (targetBasisPhase_mem_unitary a)

private theorem isGateProduct_targetGuardedEuler [Nonempty T] (a b : T → Bool) (hab : a ≠ b)
    (u v w : List (List (C × Bool) × ℝ)) (k : ℕ)
    (hu : ∀ p ∈ u, p.1.length ≤ k) (hv : ∀ p ∈ v, p.1.length ≤ k)
    (hw : ∀ p ∈ w, p.1.length ≤ k) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      ((u.length + v.length + w.length) * (6 * (2 ^ (Fintype.card T + k) : ℕ) ^ 4))
      (targetByControlWord (fun c ↦
        targetPairPhase a b (guardedAngle u c) *
        targetRealRotation a b (guardedAngle v c) *
        targetPairPhase a b (guardedAngle w c))) := by
  have h₁ := isGateProduct_targetByControlWord_guardedAngle u k hu (targetPairPhase a b)
    (targetPairPhase_zero a b) (targetPairPhase_add a b hab) (targetPairPhase_mem_unitary a b hab)
  have h₂ := isGateProduct_targetByControlWord_guardedAngle v k hv (targetRealRotation a b)
    (targetRealRotation_zero a b) (targetRealRotation_add a b hab)
    (targetRealRotation_mem_unitary a b hab)
  have h₃ := isGateProduct_targetByControlWord_guardedAngle w k hw (targetPairPhase a b)
    (targetPairPhase_zero a b) (targetPairPhase_add a b hab) (targetPairPhase_mem_unitary a b hab)
  simpa only [targetByControlWord_mul, Nat.add_mul] using (h₁.mul h₂).mul h₃

/-- Synthesis from the three word outputs of a Givens controller.
The enclosing guard can select a pivot pair. Each phase bit occurs in
two phase factors and two disjoint sign branches, and each mixing bit
occurs in one rotation. A term reads at most two bits beyond the
enclosing guard. -/
theorem isGateProduct_targetGivensWords [Nonempty T] (a b : T → Bool) (hab : a ≠ b)
    (g α β θ : List (C × Bool)) (sa sb : C × Bool) (d : ℝ) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      ((4 * α.length + 4 * β.length + θ.length) *
        (6 * (2 ^ (Fintype.card T + (g.length + 2)) : ℕ) ^ 4))
      (targetByControlWord (fun c ↦ if guardValue c g then
        twoLevel a b (givensEuler (signedLiteralAngle d sa α c) (signedLiteralAngle d sb β c)
          (d * ((literalWord θ c).toNat : ℝ))) else 1)) := by
  let u := signedWordAngleTerms g ((-1 / 2) * d) sa α ++
    signedWordAngleTerms g ((-1 / 2) * d) sb β
  let v := wordAngleTerms g (-d) θ
  let w := signedWordAngleTerms g ((-1 / 2) * d) sa α ++
    signedWordAngleTerms g ((1 / 2) * d) sb β
  have hmem {d₁ d₂ : ℝ} {p : List (C × Bool) × ℝ}
      (hp : p ∈ signedWordAngleTerms g d₁ sa α ++ signedWordAngleTerms g d₂ sb β) :
      p.1.length ≤ g.length + 2 := by
    rcases List.mem_append.mp hp with hp | hp
    · exact (signedWordAngleTerms_guard_length g d₁ sa α p hp).le
    · exact (signedWordAngleTerms_guard_length g d₂ sb β p hp).le
  have hv : ∀ p ∈ v, p.1.length ≤ g.length + 2 := by
    intro p hp
    rw [wordAngleTerms_guard_length g (-d) θ p hp]
    omega
  have hu : ∀ p ∈ u, p.1.length ≤ g.length + 2 := fun _ hp ↦ hmem hp
  have hw : ∀ p ∈ w, p.1.length ≤ g.length + 2 := fun _ hp ↦ hmem hp
  have h := isGateProduct_targetGuardedEuler a b hab u v w (g.length + 2) hu hv hw
  have hcount : u.length + v.length + w.length = 4 * α.length + 4 * β.length + θ.length := by
    simp only [u, v, w, List.length_append, signedWordAngleTerms_length, wordAngleTerms_length]
    omega
  have hdecode (c : C → Bool) :
      targetPairPhase a b (guardedAngle u c) * targetRealRotation a b (guardedAngle v c) *
        targetPairPhase a b (guardedAngle w c) =
      if guardValue c g then
        twoLevel a b (givensEuler (signedLiteralAngle d sa α c) (signedLiteralAngle d sb β c)
          (d * ((literalWord θ c).toNat : ℝ))) else 1 := by
    by_cases hc : guardValue c g
    · have hleft : guardedAngle u c = -(signedLiteralAngle d sa α c +
            signedLiteralAngle d sb β c) / 2 := by
        simp only [u, guardedAngle_append, guardedAngle_signedWordAngleTerms, hc, ite_true]
        change signedLiteralAngle ((-1 / 2) * d) sa α c +
            signedLiteralAngle ((-1 / 2) * d) sb β c = _
        rw [signedLiteralAngle_scale, signedLiteralAngle_scale]
        ring
      have hright : guardedAngle w c = -(signedLiteralAngle d sa α c -
            signedLiteralAngle d sb β c) / 2 := by
        simp only [w, guardedAngle_append, guardedAngle_signedWordAngleTerms, hc, ite_true]
        change signedLiteralAngle ((-1 / 2) * d) sa α c +
            signedLiteralAngle ((1 / 2) * d) sb β c = _
        rw [signedLiteralAngle_scale, signedLiteralAngle_scale]
        ring
      have hmid : guardedAngle v c = -(d * ((literalWord θ c).toNat : ℝ)) := by
        simp [v, guardedAngle_wordAngleTerms, hc, neg_mul]
      rw [hleft, hmid, hright, ite_eq_left hc]
      unfold targetPairPhase targetRealRotation givensEuler
      rw [twoLevel_mul hab, twoLevel_mul hab]
    · simp [hc, u, v, w, guardedAngle_append, guardedAngle_signedWordAngleTerms,
        guardedAngle_wordAngleTerms]
  rw [hcount, show (fun c ↦ targetPairPhase a b (guardedAngle u c) *
      targetRealRotation a b (guardedAngle v c) * targetPairPhase a b (guardedAngle w c)) =
      _ from funext hdecode] at h
  exact h

end MPUCircuit
