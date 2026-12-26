/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.MaximallyEntangled
public import QICLean.ManyBody.Sites.Product.ProductVector

/-!
# Pinned qubit chains with affine transfer matrices

The nearest-neighbor bra `⟨01| − s⟨00| − r⟨10|` sends the spinor
`|0⟩ + z|1⟩` to the line of `|0⟩ + (s + r z)|1⟩`. With the first spin pinned,
the simultaneous kernel consists of the scalar multiples of the resulting product
vector. The coefficient calculation quantifies over arbitrary vectors of the chain and
permits a singular transfer matrix at any bond.

For transfer matrices of rank-one two-qubit constraints see N. de Beaudrap and
S. Gharibian, *A Linear Time Algorithm for Quantum 2-SAT*, Section 2.2,
<https://doi.org/10.4230/LIPIcs.CCC.2016.27>.
-/

@[expose] public section

namespace AffineQubitChain

open QuantumCircuit

/-- The sequence of spinor parameters obtained from an input and an affine map
at each bond. -/
noncomputable def propagatedParameter {n : ℕ} (input : ℂ) (s r : Fin n → ℂ) :
    Fin (n + 1) → ℂ :=
  Fin.induction input fun i z ↦ s i + r i * z

@[simp] theorem propagatedParameter_zero {n : ℕ} (input : ℂ) (s r : Fin n → ℂ) :
    propagatedParameter input s r 0 = input :=
  Fin.induction_zero ..

@[simp] theorem propagatedParameter_succ {n : ℕ} (input : ℂ) (s r : Fin n → ℂ)
    (i : Fin n) :
    propagatedParameter input s r i.succ = s i + r i * propagatedParameter input s r i.castSucc :=
  Fin.induction_succ ..

/-- The computational-basis coefficient of the product of the spinors
`|0⟩ + zᵢ|1⟩`. -/
noncomputable def productState {n : ℕ} (z : Fin n → ℂ) : (Fin n → Fin 2) → ℂ :=
  productVector fun i b ↦ if b = 0 then 1 else z i

@[simp] theorem productState_cons {n : ℕ} (z : Fin (n + 1) → ℂ)
    (b : Fin 2) (w : Fin n → Fin 2) :
    productState z (Fin.cons b w) =
      (if b = 0 then 1 else z 0) * productState (Fin.tail z) w := by
  simp [productState, productVector, Fin.prod_univ_succ, Fin.tail]

/-- The first spin lies in the line of `|0⟩ + z|1⟩`, with arbitrary spectator spins. -/
def IsPinned {n : ℕ} (z : ℂ) (ψ : (Fin (n + 1) → Fin 2) → ℂ) : Prop :=
  ∀ w : Fin n → Fin 2, ψ (Fin.cons 1 w) = z * ψ (Fin.cons 0 w)

/-- Each nearest-neighbor bra `⟨01| − sᵢ⟨00| − rᵢ⟨10|` annihilates the state.
The first clause tests the first bond at every suffix. The second tests all
remaining bonds at each choice of first spin. -/
def SatisfiesBonds : {n : ℕ} → (Fin n → ℂ) → (Fin n → ℂ) →
    ((Fin (n + 1) → Fin 2) → ℂ) → Prop
  | 0, _, _, _ => True
  | n + 1, s, r, ψ =>
    (∀ w : Fin n → Fin 2, ψ (Fin.cons 0 (Fin.cons 1 w)) =
      s 0 * ψ (Fin.cons 0 (Fin.cons 0 w)) + r 0 * ψ (Fin.cons 1 (Fin.cons 0 w))) ∧
    ∀ b : Fin 2, SatisfiesBonds (Fin.tail s) (Fin.tail r) (fun w ↦ ψ (Fin.cons b w))

/-- Cutting off a pinned spin leaves the next spin pinned to its affine image. -/
theorem IsPinned.tail {n : ℕ} {s r : Fin (n + 1) → ℂ} {z : ℂ}
    {ψ : (Fin (n + 2) → Fin 2) → ℂ} (hp : IsPinned z ψ) (hb : SatisfiesBonds s r ψ) :
    IsPinned (s 0 + r 0 * z) (fun w ↦ ψ (Fin.cons 0 w)) := by
  intro w
  dsimp only
  rw [hb.1 w, hp (Fin.cons 0 w)]
  ring

@[simp] theorem cons_zero_zero {n : ℕ} :
    Fin.cons (α := fun _ : Fin (n + 1) ↦ Fin 2) 0 0 = 0 := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

private theorem eq_mul_productState_of_pinned {n : ℕ} (z : Fin (n + 1) → ℂ)
    (s r : Fin n → ℂ) (ψ : (Fin (n + 1) → Fin 2) → ℂ)
    (hz : ∀ i, z i.succ = s i + r i * z i.castSucc)
    (hp : IsPinned (z 0) ψ) (hb : SatisfiesBonds s r ψ) (w : Fin (n + 1) → Fin 2) :
    ψ w = ψ 0 * productState z w := by
  induction n with
  | zero =>
    obtain ⟨⟨b, u⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin 1 ↦ Fin 2).surjective w
    change ψ (Fin.cons b u) = ψ 0 * productState z (Fin.cons b u)
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    have hsingle := hp (0 : Fin 0 → Fin 2)
    rw [cons_zero_zero] at hsingle
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · rw [cons_zero_zero]
      simp [productState, productVector]
    · rw [hsingle, productState_cons]
      simp [productState, productVector, mul_comm]
  | succ n ih =>
    have hp' : IsPinned (Fin.tail z 0) (fun u ↦ ψ (Fin.cons 0 u)) := by
      change IsPinned (z (Fin.succ 0)) _
      rw [hz 0]
      exact hp.tail hb
    obtain ⟨⟨b, u⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (n + 2) ↦ Fin 2).surjective w
    change ψ (Fin.cons b u) = ψ 0 * productState z (Fin.cons b u)
    have hval := ih (Fin.tail z) (Fin.tail s) (Fin.tail r) (fun v ↦ ψ (Fin.cons 0 v))
      (fun i ↦ hz i.succ) hp' (hb.2 0) u
    rw [cons_zero_zero] at hval
    fin_cases b <;> simp [productState_cons, hp u, hval, mul_left_comm]

private theorem pinned_bonds_smul_productState {n : ℕ} (z : Fin (n + 1) → ℂ)
    (s r : Fin n → ℂ) (hz : ∀ i, z i.succ = s i + r i * z i.castSucc) (c : ℂ) :
    IsPinned (z 0) (c • productState z) ∧ SatisfiesBonds s r (c • productState z) := by
  refine ⟨fun w ↦ ?_, ?_⟩
  · simp [productState_cons, mul_left_comm]
  · induction n generalizing c with
    | zero => trivial
    | succ n ih =>
      refine ⟨fun w ↦ ?_, fun b ↦ ?_⟩
      · have hstep : z 1 = s 0 + r 0 * z 0 := hz 0
        simp [productState_cons, Fin.tail, hstep]
        ring
      · have hb := ih (Fin.tail z) (Fin.tail s) (Fin.tail r) (fun i ↦ hz i.succ)
          (c * (if b = 0 then 1 else z 0))
        convert hb using 1
        funext w
        simp [productState_cons, mul_assoc]

/-- The joint kernel of the endpoint pin and all affine bond constraints is the
line of the propagated product. The input state `ψ` is arbitrary. -/
theorem pinned_bonds_iff_mem_span_productState {n : ℕ} (input : ℂ) (s r : Fin n → ℂ)
    (ψ : (Fin (n + 1) → Fin 2) → ℂ) :
    IsPinned input ψ ∧ SatisfiesBonds s r ψ ↔
      ψ ∈ Submodule.span ℂ {productState (propagatedParameter input s r)} := by
  let z := propagatedParameter input s r
  have hz (i : Fin n) : z i.succ = s i + r i * z i.castSucc :=
    propagatedParameter_succ input s r i
  constructor
  · rintro ⟨hp, hb⟩
    exact Submodule.mem_span_singleton.mpr ⟨ψ 0, funext fun w ↦
      (eq_mul_productState_of_pinned z s r ψ hz (by simpa [z] using hp) hb w).symm⟩
  · intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    simpa only [z, propagatedParameter_zero] using pinned_bonds_smul_productState z s r hz c

@[simp] theorem productState_zero {n : ℕ} (z : Fin n → ℂ) :
    productState z 0 = 1 := by
  simp [productState, productVector]

private theorem productState_snoc {n : ℕ} (z : Fin (n + 1) → ℂ)
    (w : Fin n → Fin 2) (b : Fin 2) :
    productState z (Fin.snoc w b) =
      productState (Fin.init z) w * (if b = 0 then 1 else z (Fin.last n)) := by
  simp [productState, productVector, Fin.prod_univ_castSucc, Fin.init]

/-- The singlet bra on the two output spins vanishes for every choice of the
remaining spins in the two chains. -/
def SatisfiesOutputComparison {m n : ℕ}
    (ψ : (Fin (m + 1) → Fin 2) → (Fin (n + 1) → Fin 2) → ℂ) : Prop :=
  ∀ (u : Fin m → Fin 2) (v : Fin n → Fin 2),
    ψ (Fin.snoc u 0) (Fin.snoc v 1) = ψ (Fin.snoc u 1) (Fin.snoc v 0)

/-- Nonzero product states pass the output comparison precisely when the two
output parameters agree. -/
theorem satisfiesOutputComparison_productState_iff {m n : ℕ} (z : Fin (m + 1) → ℂ)
    (w : Fin (n + 1) → ℂ) (c : ℂ) :
    SatisfiesOutputComparison (fun x y ↦ c * productState z x * productState w y) ↔
      c = 0 ∨ z (Fin.last m) = w (Fin.last n) := by
  constructor
  · intro h
    have hlast := h 0 0
    simp only [productState_snoc, productState_zero, one_mul, ite_true, mul_one,
      one_ne_zero, ite_false] at hlast
    by_cases hc : c = 0
    · exact Or.inl hc
    · exact Or.inr (mul_left_cancel₀ hc hlast.symm)
  · rintro (rfl | h) u v
    · simp
    · simp [productState_snoc, h]
      ring

/-- For an arbitrary joint vector satisfying both pinned chains, the two
outputs pass the singlet test if and only if their parameters agree or the
joint vector vanishes. The two programs and lengths may differ. -/
theorem satisfiesOutputComparison_iff_of_pinned_bonds {m n : ℕ}
    (z : Fin (m + 1) → ℂ) (w : Fin (n + 1) → ℂ)
    (s r : Fin m → ℂ) (t q : Fin n → ℂ)
    (hz : ∀ i, z i.succ = s i + r i * z i.castSucc)
    (hw : ∀ i, w i.succ = t i + q i * w i.castSucc)
    (ψ : (Fin (m + 1) → Fin 2) → (Fin (n + 1) → Fin 2) → ℂ)
    (hL : ∀ y, IsPinned (z 0) (fun x ↦ ψ x y) ∧ SatisfiesBonds s r (fun x ↦ ψ x y))
    (hR : ∀ x, IsPinned (w 0) (ψ x) ∧ SatisfiesBonds t q (ψ x)) :
    SatisfiesOutputComparison ψ ↔ ψ = 0 ∨ z (Fin.last m) = w (Fin.last n) := by
  have hψ : ψ = fun x y ↦ ψ 0 0 * productState z x * productState w y := by
    funext x y
    obtain ⟨hp, hb⟩ := hL y
    have hleft := eq_mul_productState_of_pinned z s r (fun v ↦ ψ v y) hz hp hb x
    have hright := eq_mul_productState_of_pinned w t q (ψ 0) hw (hR 0).1 (hR 0).2 y
    change ψ x y = ψ 0 y * productState z x at hleft
    rw [hleft, hright, mul_right_comm]
  have hzero : ψ 0 0 = 0 ↔ ψ = 0 := by
    constructor
    · intro h
      funext x y
      simpa only [h, zero_mul, Pi.zero_apply] using congrFun (congrFun hψ x) y
    · rintro rfl
      rfl
  calc
    SatisfiesOutputComparison ψ ↔ _ := Iff.of_eq (congrArg SatisfiesOutputComparison hψ)
    _ ↔ _ := (satisfiesOutputComparison_productState_iff z w _).trans (or_congr hzero Iff.rfl)

open scoped Matrix
open Matrix

/-- Coefficients of the product of the two unnormalized output spinors. -/
noncomputable def outputProduct (z w : ℂ) (p : Fin 2 × Fin 2) : ℂ :=
  (if p.1 = 0 then 1 else z) * (if p.2 = 0 then 1 else w)

private theorem re_dotProduct_antisymmetric (v : Fin 2 × Fin 2 → ℂ) :
    (star v ⬝ᵥ (swapAntisymmetricProjection 2 *ᵥ v)).re =
      Complex.normSq (v (0, 1) - v (1, 0)) / 2 := by
  simp [swapAntisymmetricProjection, swapSymmetricProjection, mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, swapMatrix,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem re_normSq_outputProduct (z w : ℂ) :
    (star (outputProduct z w) ⬝ᵥ outputProduct z w).re =
      (1 + Complex.normSq z) * (1 + Complex.normSq w) := by
  simp [outputProduct, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Normalized expectation of the output singlet projector for two arbitrary
affine-chain output parameters. -/
theorem rayleighQuotient_outputProduct (z w : ℂ) :
    (star (outputProduct z w) ⬝ᵥ (swapAntisymmetricProjection 2 *ᵥ outputProduct z w)).re /
        (star (outputProduct z w) ⬝ᵥ outputProduct z w).re =
      Complex.normSq (w - z) / (2 * (1 + Complex.normSq z) * (1 + Complex.normSq w)) := by
  rw [re_dotProduct_antisymmetric, re_normSq_outputProduct]
  simp [outputProduct, div_div, mul_assoc]

end AffineQubitChain
