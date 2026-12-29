/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TNLean.Network.Routing.Powers
public import TNLean.Network.DependentBond.DependentDiagonalContraction

/-!
# Realizing the flow on the given bonds

Keep the original edges and all their bits, irrespective of how many
a flow uses. Compare the signed wire contraction to the usual complex
tensor network with a full identity matrix on each bond. Padding
unused coordinates with zeros changes neither the coefficients nor
the set of vertices on which parameters vary.
-/

@[expose] public section

noncomputable section
open TNLean.Network.DependentBondNetwork
namespace TNLean.Network.Routing.Graph

variable {V E : Type*} (G : Graph V E) (a : V → ℕ)

/-- An index on the entire edge, including bits left unused by a flow. -/
abbrev Bond (e : E) := Fin (G.width e) → Bool

/-- Site tensors with the prescribed physical and virtual dimensions. -/
abbrev SiteTensors :=
  (v : V) → LocalConfig G.left G.right G.Bond v → (Fin (a v) → Bool) → ℂ

variable [Fintype V] [Fintype E] [DecidableEq E]

/-- Identity matrices pair the two incidences of each bond. -/
def fullContract (A : G.SiteTensors a) : Config a → ℂ :=
  network G.left G.right G.Bond A (fun _ ↦ 1)

variable {G a} {f : E → ℤ}

/-- The sum with one index per edge. -/
theorem fullContract_eq (A : G.SiteTensors a) (x : Config a) :
    G.fullContract a A x =
      ∑ u : (e : E) → G.Bond e, ∏ i, A i (fun p ↦ u p.val.1) (x i) := by
  exact sum_identityWeight_mul G.Bond fun β ↦
    ∏ v, A v (endpointSiteEquiv G.left G.right G.Bond β v) (x v)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem Bounded.bits (h : G.Bounded f) (e : E) : (f e).natAbs ≤ G.width e := by
  have := h e
  omega

/-- Store the active bits in an initial segment of the bond. -/
def Bounded.pad (_h : G.Bounded f) (u : Wire f → Bool) (e : E) : G.Bond e :=
  fun k ↦ if hk : k.val < (f e).natAbs then u ⟨e, ⟨k.val, hk⟩⟩ else false

/-- Read the active bits back from the full bond labels. -/
def Bounded.trim (h : G.Bounded f) (v : (e : E) → G.Bond e) (w : Wire f) : Bool :=
  v w.1 (Fin.castLE (h.bits w.1) w.2)

omit [Fintype V] [Fintype E] [DecidableEq E] in
@[simp] theorem Bounded.trim_pad (h : G.Bounded f) (u : Wire f → Bool) :
    h.trim (h.pad u) = u := by
  funext w
  simp [trim, pad]

/-- At the head or tail of an edge, every unused bit is held at zero. -/
def Allowed (G : Graph V E) (f : E → ℤ) {i : V}
    (c : LocalConfig G.left G.right G.Bond i) : Prop :=
  ∀ (p : IncidentEndpoint G.left G.right i) (k : Fin (G.width p.val.1)),
    (f p.val.1).natAbs ≤ k.val → c p k = false

/-- The receiving end of a wire in the reference orientation. -/
def receive {i : V} (w : G.Incoming f i) : IncidentEndpoint G.left G.right i :=
  ⟨(w.val.1, decide (0 ≤ f w.val.1)), by
    simpa [dst, endpointVertex] using w.property⟩

/-- The sending end of a wire in the reference orientation. -/
def send {i : V} (w : G.Outgoing f i) : IncidentEndpoint G.left G.right i :=
  ⟨(w.val.1, decide (¬ 0 ≤ f w.val.1)), by
    by_cases hw : 0 ≤ f w.val.1 <;> simpa [src, endpointVertex, hw] using w.property⟩

open scoped Classical in
/-- Each new tensor uses only the old tensor at the same vertex. -/
def Bounded.extend (h : G.Bounded f) (T : G.Tensors a f ℂ) : G.SiteTensors a :=
  fun i c x ↦ if G.Allowed f c then
    T i x
      (fun w ↦ c (receive w) (Fin.castLE (h.bits w.val.1) w.val.2))
      (fun w ↦ c (send w) (Fin.castLE (h.bits w.val.1) w.val.2))
    else 0

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem Bounded.allowed_pad (h : G.Bounded f) (u : Wire f → Bool) (i : V) :
    G.Allowed f (i := i) (fun p ↦ h.pad u p.val.1) := by
  intro p k hk
  simp [pad, not_lt.mpr hk]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem Bounded.pad_trim (h : G.Bounded f) (v : (e : E) → G.Bond e)
    (hv : ∀ i, G.Allowed f (i := i) (fun p ↦ v p.val.1)) : h.pad (h.trim v) = v := by
  funext e k
  unfold pad
  split
  · rfl
  · next hk =>
    exact (hv (G.left e) ⟨(e, false), rfl⟩ k (not_lt.mp hk)).symm

/-- Extending each tensor independently preserves every coefficient, even on a loop. -/
theorem Bounded.fullContract_extend (h : G.Bounded f) (T : G.Tensors a f ℂ) :
    G.fullContract a (h.extend T) = contract T := by
  classical
  funext x
  rw [fullContract_eq, contract]
  refine (Fintype.sum_of_injective h.pad (Function.LeftInverse.injective h.trim_pad) _ _ ?_ ?_).symm
  · intro v hv
    by_cases hw : ∀ i, G.Allowed f (i := i) (fun p ↦ v p.val.1)
    · exact (hv ⟨_, h.pad_trim v hw⟩).elim
    push Not at hw
    obtain ⟨i, hi⟩ := hw
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [extend, hi])
  · intro u
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [extend]
    rw [ite_eq_left (h.allowed_pad u i)]
    simp [entry, receive, send, pad]

/-- The signed widths corresponding to the entire prescribed alphabet in
the given orientation. They need not solve a flow problem. -/
def fullWidth (G : Graph V E) (e : E) : ℤ := G.width e

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem bounded_fullWidth (G : Graph V E) : G.Bounded G.fullWidth := by
  intro e
  simp [fullWidth]

/-- Every assignment of the bond indices is an assignment to all the wires. -/
def bondEquiv (G : Graph V E) : (Wire G.fullWidth → Bool) ≃ ((e : E) → G.Bond e) where
  toFun := G.bounded_fullWidth.pad
  invFun := G.bounded_fullWidth.trim
  left_inv := G.bounded_fullWidth.trim_pad
  right_inv v := G.bounded_fullWidth.pad_trim v fun _ _ k hk ↦ by
    exact (not_le.mpr k.isLt (by simpa only [fullWidth, Int.natAbs_natCast] using hk)).elim

/-- Assemble the incoming and outgoing bits into a local configuration on the bonds. -/
def joinBits (G : Graph V E) {v : V}
    (t : G.Incoming G.fullWidth v → Bool) (s : G.Outgoing G.fullWidth v → Bool) :
    LocalConfig G.left G.right G.Bond v
  | ⟨(e, true), he⟩, k =>
    t ⟨⟨e, ⟨k.val, by simp [fullWidth]⟩⟩, by
      simpa [dst, fullWidth, endpointVertex] using he⟩
  | ⟨(e, false), he⟩, k =>
    s ⟨⟨e, ⟨k.val, by simp [fullWidth]⟩⟩, by
      simpa [src, fullWidth, endpointVertex] using he⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem joinBits_apply (G : Graph V E) (v : V) (u : Wire G.fullWidth → Bool) :
    G.joinBits (v := v) (fun w ↦ u w.val) (fun w ↦ u w.val) =
      fun p : IncidentEndpoint G.left G.right v ↦ G.bondEquiv u p.val.1 := by
  funext p k
  rcases p with ⟨⟨e, b⟩, hp⟩
  cases b <;> simp [joinBits, bondEquiv, Bounded.pad, fullWidth]

/-- Express ordinary site tensors in their individual bit coordinates. -/
def onWires (A : G.SiteTensors a) : G.Tensors a G.fullWidth ℂ :=
  fun i x t s ↦ A i (G.joinBits t s) x

theorem contract_onWires (A : G.SiteTensors a) : contract (onWires A) = G.fullContract a A := by
  funext x
  rw [contract, fullContract_eq, ← G.bondEquiv.sum_comp]
  simp only [entry, onWires, joinBits_apply]

/-- Padding and regrouping wires gives equality of the two density tests. -/
theorem denseRange_fullContract_iff (G : Graph V E) (a : V → ℕ) :
    DenseRange (G.fullContract a) ↔ G.DenseContractions a ℂ := by
  constructor
  · intro h
    refine ⟨_, G.bounded_fullWidth, fun y ↦ closure_mono ?_ (h y)⟩
    rintro _ ⟨A, rfl⟩
    exact ⟨_, contract_onWires A⟩
  · rintro ⟨f, hf, h⟩ y
    refine closure_mono ?_ (h y)
    rintro _ ⟨T, rfl⟩
    exact ⟨_, hf.fullContract_extend T⟩

/-- Universal representation with a single variable tensor at `z` on the prescribed bonds. -/
def IsUniversalAt (G : Graph V E) (a : V → ℕ) (z : V) : Prop :=
  ∃ A : (Config a → ℂ) → G.SiteTensors a,
    (∀ x y i, i ≠ z → A x i = A y i) ∧ ∀ x, G.fullContract a (A x) = x

theorem OneTable.isUniversalAt {z : V} (h : G.OneTable a ℂ z f) : G.IsUniversalAt a z := by
  obtain ⟨hf, T, ht, he⟩ := h
  refine ⟨fun x ↦ hf.extend (T x), ?_, fun x ↦ (hf.fullContract_extend (T x)).trans (he x)⟩
  intro x y i hi
  funext c p
  simp only [Bounded.extend, ht x y i hi]

/-- At the original, full bond dimensions, density at one sufficiently large power is
equivalent to exact universality at every power with the same variable vertex. -/
theorem full_power_test (G : Graph V E) (a : V → ℕ) {n : ℕ}
    (hn : Fintype.card V < 2 ^ n) :
    DenseRange ((G.power n).fullContract (fun i ↦ n * a i)) ↔
      ∃ z, ∀ m : ℕ, (G.power m).IsUniversalAt (fun i ↦ m * a i) z := by
  constructor
  · intro h
    obtain ⟨z, f, hf⟩ := (G.power_test a hn).mp ((denseRange_fullContract_iff _ _).mp h)
    exact ⟨z, fun m ↦ (hf m).isUniversalAt⟩
  · rintro ⟨z, h⟩
    obtain ⟨A, _, ha⟩ := h n
    exact Function.Surjective.denseRange fun x ↦ ⟨A x, ha x⟩

end TNLean.Network.Routing.Graph
