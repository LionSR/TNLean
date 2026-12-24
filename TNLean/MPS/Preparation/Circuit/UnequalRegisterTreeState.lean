/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Circuit.UnequalRegisterTree
public import QICLean.Circuit.Compile.ChainUniversality
public import QICLean.Circuit.Model.Measurement
public import QICLean.Circuit.Protocol.Teleportation.Hop
public import TNLean.MPS.Preparation.Tree.SupportedPolarTree

/-!
# Register implementation of coherent binary isometries

Let `V_n : ℂ^χ → (ℂ^d)^{⊗n}` and `W_{l,r} : ℂ^χ → ℂ^χ ⊗ ℂ^χ` be isometries
satisfying `V_{l+r} = (V_l ⊗ V_r) W_{l,r}`. The virtual dimension `χ` is arbitrary.
On a block cut into unequal leaves, extend each `W` to a unitary on its two registers,
and each leaf map `V` to a unitary on its physical sites. Their product implements `V_n`
on every encoded input simultaneously.

The equality concerns every output configuration of the original physical block. It neither
traces out an environment nor makes the gates depend on a sector label. The polar maps of
normal tensors and the polar maps restricted to a common support are both instances.

The position-dependent versions allow a separate map at each leaf and binary vertex.
Local leaf and binary amplitude identities determine the full placed gate product
(`intervalTreeOp_apply`), with all physical output sites retained, and
`exists_rounds_blockLayerOp_treeUnitaryOp` compiles arbitrary position-dependent unitary
node and leaf maps into measurement rounds of depth `O(h)`.

Source: arXiv:2307.01696, eqs. (11) and (16), "Tree-RG circuit with measurements", and
"Long-range MPS using measurements".

## Measurement implementation of coherent isometry trees

Binary trees with fixed-width registers and uniformly bounded physical leaves have
measurement implementations in depth proportional to their height. The virtual dimension
is arbitrary. The measurement circuit implements the same linear map on every admissible input,
with an outcome scalar independent of that input, so superpositions across canonical sectors
remain coherent. The output equality includes all physical sites, including the temporary registers.

Source: arXiv:2307.01696, eq. (16) and "Tree-RG circuit with measurements".

### References

* arXiv:2307.01696, "Tree-RG circuit with measurements" and
  "Long-range MPS using measurements".

It also contains the following results.

* `MPSPreparation.treeBlockOp_apply_supportedCfgPolarIso`,
  `MPSPreparation.exists_rounds_blockLayerOp_supportedPolarTree`: coherent measurement
  implementations of supported polar trees.
-/

@[expose] public section

section UnequalRegisterTreeState

section

open Matrix MPSTensor
open scoped BigOperators
open QuantumCircuit

namespace MPSPreparation

section State

variable {d s χ h n : ℕ} {w : ℕ → ℕ}

private theorem append_inj {u v u' v' : Cfg d s} (he : Fin.append u v = Fin.append u' v') :
    u = u' ∧ v = v' := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · have := congrFun he (Fin.castAdd s i)
    rwa [Fin.append_left, Fin.append_left] at this
  · have := congrFun he (Fin.natAdd s i)
    rwa [Fin.append_right, Fin.append_right] at this

private theorem append_apply_lt (u v : Cfg d s) (t : Fin (s + s)) (ht : t.val < s) :
    Fin.append u v t = u ⟨t.val, ht⟩ :=
  Fin.append_left u v ⟨t.val, ht⟩

private theorem append_apply_ge (u v : Cfg d s) (t : Fin (s + s)) (ht : s ≤ t.val) :
    Fin.append u v t = v ⟨t.val - s, by omega⟩ := by
  calc Fin.append u v t = Fin.append u v (Fin.natAdd s ⟨t.val - s, by omega⟩) := by
        congr 1; ext; simp only [Fin.val_natAdd]; omega
    _ = _ := Fin.append_right u v _

/-! ### Inputs and configurations -/

variable [NeZero d] [NeZero s]

/-- The input of the unitary of the node `p` of depth `j`: at the root the input `ι₀ x`, below it
the register `enc x` in the first register of an even node and in the last register of an odd
one, the other register in `|0⟩`.

arXiv:2307.01696, eqs. (11) and (16): every isometry of eq. (16) takes one register `ℂ^χ`. -/
def treeInput (ι₀ : Fin χ → Cfg d (s + s)) (enc : Fin χ → Cfg d s) (j p : ℕ)
    (x : Fin χ) : Cfg d (s + s) :=
  if j = 0 then ι₀ x else if p % 2 = 0 then Fin.append (enc x) 0 else Fin.append 0 (enc x)

omit [NeZero s] in
theorem treeInput_injective {ι₀ : Fin χ → Cfg d (s + s)} {enc : Fin χ → Cfg d s}
    (hι₀ : Function.Injective ι₀) (henc : Function.Injective enc) (j p : ℕ) :
    Function.Injective (treeInput ι₀ enc j p) := by
  intro x x' he
  unfold treeInput at he
  split_ifs at he
  · exact hι₀ he
  · exact henc (append_inj he).1
  · exact henc (append_inj he).2

variable (hT : IsTreeLayout h s n w)

/-- The configuration of a block carrying the inputs `x p` of the nodes of depth `j` on their
registers and `|0⟩` elsewhere. -/
noncomputable def nodeCfg (ι₀ : Fin χ → Cfg d (s + s)) (enc : Fin χ → Cfg d s)
    (j : ℕ) (x : Fin (2 ^ j) → Fin χ) : Cfg d n :=
  placeCfg (fun p : Fin (2 ^ j) => nodeWindow hT j p) fun p => treeInput ι₀ enc j p (x p)

/-- The configuration of the sites of the node `p` of depth `j`. -/
def segCfg (j p : ℕ) (τ : Cfg d n) : Cfg d (nodeLen h n w j p) :=
  fun i => τ ⟨(nodeStart h w j p + i.val) % n, Nat.mod_lt _ hT.pos⟩

/-- The two registers of the leaf `p`, as sites of the leaf. -/
def leafRegWindow (p : Fin (2 ^ (h + 1))) (t : Fin (s + s)) : Fin (leafLen h n w p) :=
  ⟨(if t.val < s then t.val else w p - (s + s) + t.val) % leafLen h n w p,
    Nat.mod_lt _ (by have := two_mul_le_leafLen hT p.isLt; have := NeZero.pos s; omega)⟩

theorem leafRegWindow_val (p : Fin (2 ^ (h + 1))) (t : Fin (s + s)) :
    (leafRegWindow hT p t).val = if t.val < s then t.val else w p - (s + s) + t.val := by
  refine Nat.mod_eq_of_lt ?_
  have h1 := two_mul_le_leafLen hT p.isLt
  have h2 := hT.two_mul_le p p.isLt
  have h3 : w p ≤ leafLen h n w p := by
    have := leafOffset_add_leafLen hT p.isLt
    have := leafOffset_mono (w := w) (show p.val + 1 ≤ 2 ^ (h + 1) from p.isLt)
    have := hT.le
    rw [leafLen_eq, leafOffset_succ] at *
    split_ifs <;> omega
  have := t.isLt
  split_ifs <;> omega

theorem leafRegWindow_injective₂ (p : Fin (2 ^ (h + 1))) :
    Function.Injective fun pt : Fin 1 × Fin (s + s) => leafRegWindow hT p pt.2 := by
  rintro ⟨u, t⟩ ⟨u', t'⟩ he
  simp only at he
  have he' := congrArg Fin.val he
  simp only [leafRegWindow_val] at he'
  have := hT.two_mul_le p p.isLt
  refine Prod.ext (Subsingleton.elim _ _) (Fin.ext ?_)
  change t.val = t'.val
  have := t.isLt; have := t'.isLt
  split_ifs at he' <;> omega

/-- The input of the leaf `p`: the input of depth `h + 1` on its two registers. -/
noncomputable def leafInput (ι₀ : Fin χ → Cfg d (s + s)) (enc : Fin χ → Cfg d s)
    (p : Fin (2 ^ (h + 1))) (x : Fin χ) : Cfg d (leafLen h n w p) :=
  placeCfg (fun _ : Fin 1 => leafRegWindow hT p) fun _ => treeInput ι₀ enc (h + 1) p x

theorem leafInput_injective {ι₀ : Fin χ → Cfg d (s + s)} {enc : Fin χ → Cfg d s}
    (hι₀ : Function.Injective ι₀) (henc : Function.Injective enc) (p : Fin (2 ^ (h + 1))) :
    Function.Injective (leafInput hT ι₀ enc p) := fun _ _ he =>
  treeInput_injective hι₀ henc (h + 1) p
    (congrFun (placeCfg_injective (leafRegWindow_injective₂ hT p) he) 0)

/-! ### The gates -/

variable (V : (m : ℕ) → Matrix (Cfg d m) (Fin χ) ℂ)
  (W : ℕ → ℕ → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ)
  (ι₀ : Fin χ → Cfg d (s + s)) (enc : Fin χ → Cfg d s)

/-- The unitary of the node `p` of depth `j`: the extension of the isometry
`W : ℂ^χ → ℂ^χ ⊗ ℂ^χ` joining its two halves from its input to its two registers.

arXiv:2307.01696, eq. (16) and paragraph "Tree-RG circuit with measurements". -/
noncomputable def treeNodeGate (j p : ℕ) : Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ :=
  extUnitary (W (nodeLen h n w (j + 1) (2 * p)) (nodeLen h n w (j + 1) (2 * p + 1)))
    (treeInput ι₀ enc j p) (coarseOutput enc)

/-- The unitary of the leaf `p`: the extension of the isometry `V_ℓ` of its `ℓ` sites from its
input to all the configurations of the leaf.

arXiv:2307.01696, eq. (16), the finest isometries of the tree. -/
noncomputable def treeLeafGate (p : Fin (2 ^ (h + 1))) :
    Matrix (Cfg d (leafLen h n w p)) (Cfg d (leafLen h n w p)) ℂ :=
  extUnitary (V (leafLen h n w p)) (leafInput hT ι₀ enc p) id

/-- The tree of a block: the depths `0, …, h`, the root applied first, then the leaves.

arXiv:2307.01696, eq. (16). -/
noncomputable def treeBlockOp : Matrix (Cfg d n) (Cfg d n) ℂ :=
  treeLeafOp hT (treeLeafGate hT V ι₀ enc) *
    treeLevelsOp hT (treeNodeGate (h := h) (n := n) (w := w) W ι₀ enc) 0 (h + 1)

omit [NeZero s] in
theorem treeNodeGate_mem_unitary (j p : ℕ) :
    treeNodeGate (h := h) (n := n) (w := w) W ι₀ enc j p ∈
      unitary (Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ) :=
  extUnitary_mem_unitary _ _ _

theorem treeLeafGate_mem_unitary (p : Fin (2 ^ (h + 1))) :
    treeLeafGate hT V ι₀ enc p ∈
      unitary (Matrix (Cfg d (leafLen h n w p)) (Cfg d (leafLen h n w p)) ℂ) :=
  extUnitary_mem_unitary _ _ _

/-- The placed product of arbitrary unitary node and leaf gates is unitary.
The gates may depend on their vertices rather than only their interval lengths. -/
theorem treeLeafOp_mul_treeLevelsOp_mem_unitary {d h s n : ℕ} [NeZero s] {w : ℕ → ℕ}
    (hT : IsTreeLayout h s n w)
    (X : ℕ → ℕ → Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ)
    (U : ∀ p : Fin (2 ^ (h + 1)),
      Matrix (Cfg d (leafLen h n w p)) (Cfg d (leafLen h n w p)) ℂ)
    (hX : ∀ j p, X j p ∈ unitary (Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ))
    (hU : ∀ p : Fin (2 ^ (h + 1)), U p ∈ unitary (Matrix (Cfg d (leafLen h n w p))
      (Cfg d (leafLen h n w p)) ℂ)) :
    treeLeafOp hT U * treeLevelsOp hT X 0 (h + 1) ∈
      unitary (Matrix (Cfg d n) (Cfg d n) ℂ) := by
  classical
  have hlevel : ∀ j, j ≤ h + 1 → treeLevelOp hT X j ∈
      unitary (Matrix (Cfg d n) (Cfg d n) ℂ) := by
    intro j hj
    rw [treeLevelOp, dite_eq_left hj]
    apply Submonoid.list_prod_mem
    intro Z hZ
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hZ
    exact ManyBody.placeAlong_mem_unitaryGroup _ (hX j p)
  have hlevels : ∀ m, m ≤ h + 1 → treeLevelsOp hT X 0 m ∈
      unitary (Matrix (Cfg d n) (Cfg d n) ℂ) := by
    intro m hm
    induction m with
    | zero => exact Submonoid.one_mem _
    | succ m ih =>
      rw [treeLevelsOp, zero_add]
      exact Submonoid.mul_mem _ (hlevel m (by omega)) (ih (by omega))
  have hleaf : treeLeafOp hT U ∈ unitary (Matrix (Cfg d n) (Cfg d n) ℂ) := by
    apply Submonoid.list_prod_mem
    intro Z hZ
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hZ
    exact ManyBody.placeAlong_mem_unitaryGroup _ (hU p)
  exact Submonoid.mul_mem _ hleaf (hlevels (h + 1) le_rfl)

/-- The product of the extended node and leaf maps is unitary on the entire physical block. -/
theorem treeBlockOp_mem_unitary : treeBlockOp hT V W ι₀ enc ∈
    unitary (Matrix (Cfg d n) (Cfg d n) ℂ) :=
  treeLeafOp_mul_treeLevelsOp_mem_unitary hT
    (treeNodeGate (h := h) (n := n) (w := w) W ι₀ enc) (treeLeafGate hT V ι₀ enc)
    (fun j p => treeNodeGate_mem_unitary W ι₀ enc j p)
    (fun p => treeLeafGate_mem_unitary hT V ι₀ enc p)

/-! ### Lengths of the nodes -/

omit [NeZero d] [NeZero s] in
theorem nodeLen_two_mul_add (hT : IsTreeLayout h s n w) {j p : ℕ} (hj : j ≤ h)
    (hp : p < 2 ^ j) :
    nodeLen h n w (j + 1) (2 * p) + nodeLen h n w (j + 1) (2 * p + 1) = nodeLen h n w j p := by
  have hp1 : 2 * p < 2 ^ (j + 1) := by rw [pow_succ]; omega
  have hp2 : 2 * p + 1 < 2 ^ (j + 1) := by rw [pow_succ]; omega
  have a1 := nodeStart_add_le hT (by omega : j + 1 ≤ h + 1) hp1
  have a2 := nodeStart_add_le hT (by omega : j + 1 ≤ h + 1) hp2
  have a3 := nodeStop_le_n hT (by omega : j + 1 ≤ h + 1) hp2
  have e1 := nodeStart_two_mul (w := w) hj p
  have e2 := nodeStop_two_mul_add_one (w := w) hj p
  have e3 := nodeStop_two_mul (h := h) (w := w) j p
  have hlast : (2 * p + 1 + 1 = 2 ^ (j + 1)) ↔ (p + 1 = 2 ^ j) := by rw [pow_succ]; omega
  simp only [nodeLen, show ¬ (2 * p + 1 = 2 ^ (j + 1)) by rw [pow_succ]; omega, ↓reduceIte]
  by_cases hl : p + 1 = 2 ^ j
  · simp only [hlast.mpr hl, hl, ↓reduceIte]; omega
  · simp only [show ¬ (2 * p + 1 + 1 = 2 ^ (j + 1)) from fun h' => hl (hlast.mp h'), hl,
      ↓reduceIte]
    omega

omit [NeZero d] [NeZero s] in
theorem two_mul_le_nodeLen (hT : IsTreeLayout h s n w) {j p : ℕ} (hj : j ≤ h + 1)
    (hp : p < 2 ^ j) : s + s ≤ nodeLen h n w j p := by
  have a1 := nodeStart_add_le hT hj hp
  have a2 := nodeStop_le_n hT hj hp
  unfold nodeLen
  split_ifs <;> omega

/-! ### The configurations of consecutive depths -/

/-- The registers of the nodes of depth `j` carrying the outputs `e` of their unitaries are the
inputs of the nodes of depth `j + 1`: the output registers of a node are the input registers of
its two halves. -/
theorem placeCfg_coarseOutput_eq_nodeCfg {j : ℕ} (hj : j ≤ h)
    (e : Fin (2 ^ j) → (Fin 2 → Fin χ)) :
    placeCfg (fun p : Fin (2 ^ j) => nodeWindow hT j p) (fun p => coarseOutput enc (e p)) =
      nodeCfg hT ι₀ enc (j + 1) (unpair e) := by
  have hW := nodeWindow_injective₂ hT (by omega : j ≤ h + 1)
  have hW' := nodeWindow_injective₂ hT (by omega : j + 1 ≤ h + 1)
  funext y
  -- the value at a register of depth `j + 1`
  have key : ∀ (p' : Fin (2 ^ (j + 1))) (t : Fin (s + s)),
      placeCfg (fun p : Fin (2 ^ j) => nodeWindow hT j p) (fun p => coarseOutput enc (e p))
        (nodeWindow hT (j + 1) p' t) = treeInput ι₀ enc (j + 1) p' (unpair e p') t := by
    intro p' t
    obtain ⟨q, hqv⟩ : ∃ q : Fin (2 ^ j), q.val = p'.val / 2 := ⟨⟨p'.val / 2, by
      have := p'.isLt; have : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j; omega⟩, rfl⟩
    have hq := q.isLt
    have hun : ∀ i : Fin 2, p'.val = 2 * q.val + i.val → unpair e p' = (e q) i :=
      fun i hi => by
        rw [show p' = ⟨2 * q.val + i.val, two_mul_add_lt_two_pow q i⟩ from Fin.ext hi,
          unpair_apply]
    have hst := nodeStart_add_le hT (by omega : j ≤ h + 1) hq
    have hp1 : 2 * q.val < 2 ^ (j + 1) := by rw [pow_succ]; omega
    have hp2 : 2 * q.val + 1 < 2 ^ (j + 1) := by rw [pow_succ]; omega
    have c1 := nodeStart_add_le hT (by omega : j + 1 ≤ h + 1) hp1
    have c2 := nodeStart_add_le hT (by omega : j + 1 ≤ h + 1) hp2
    have e1 := nodeStart_two_mul (w := w) hj q.val
    have e2 := nodeStop_two_mul_add_one (w := w) hj q.val
    have e3 := nodeStop_two_mul (h := h) (w := w) j q.val
    -- the registers of depth `j + 1` that are not registers of depth `j` lie strictly inside the
    -- node `q` of depth `j`
    have hinner : ∀ (m : Fin (2 ^ j)) (t' : Fin (s + s)),
        nodeStart h w j q + s ≤ (nodeWindow hT (j + 1) p' t).val →
        (nodeWindow hT (j + 1) p' t).val + s < nodeStop h w j q →
        nodeWindow hT j m t' ≠ nodeWindow hT (j + 1) p' t := by
      intro m t' h1 h2 he
      have := congrArg Fin.val he
      rw [nodeWindow_val hT (by omega) m.isLt] at this
      rcases nodeOffset_notMem_interior hT (by omega : j ≤ h + 1) m.isLt hq t' with h' | h' <;>
        omega
    have hv := nodeWindow_val hT (by omega : j + 1 ≤ h + 1) p'.isLt t
    have := t.isLt
    rcases Nat.mod_two_eq_zero_or_one p'.val with hpar | hpar
    · have hp' : p'.val = 2 * q.val := by omega
      rw [hun 0 (by simp [hp'])]
      simp only [treeInput, show j + 1 ≠ 0 by omega, hpar, ↓reduceIte]
      by_cases ht : t.val < s
      · have hwin : nodeWindow hT (j + 1) p' t = nodeWindow hT j q t := Fin.ext (by
          rw [hv, nodeWindow_val hT (by omega) hq]
          simp only [nodeOffset, ht, ↓reduceIte, hp', e1])
        rw [hwin, placeCfg_apply hW, coarseOutput, append_apply_lt _ _ _ ht,
          append_apply_lt _ _ _ ht]
      · rw [placeCfg_apply_of_notMem _ fun m t' => hinner m t' (by
            rw [hv]; simp only [nodeOffset, ht, ↓reduceIte, hp']; omega) (by
            rw [hv]; simp only [nodeOffset, ht, ↓reduceIte, hp']; omega),
          append_apply_ge _ _ _ (by omega)]
        rfl
    · have hp' : p'.val = 2 * q.val + 1 := by omega
      rw [hun 1 (by simp [hp'])]
      simp only [treeInput, show j + 1 ≠ 0 by omega, hpar, one_ne_zero, ↓reduceIte]
      by_cases ht : t.val < s
      · rw [placeCfg_apply_of_notMem _ fun m t' => hinner m t' (by
            rw [hv]; simp only [nodeOffset, ht, ↓reduceIte, hp']; omega) (by
            rw [hv]; simp only [nodeOffset, ht, ↓reduceIte, hp']; omega),
          append_apply_lt _ _ _ ht]
        rfl
      · have hwin : nodeWindow hT (j + 1) p' t = nodeWindow hT j q t := Fin.ext (by
          rw [hv, nodeWindow_val hT (by omega) hq]
          simp only [nodeOffset, ht, ↓reduceIte, hp', e2])
        rw [hwin, placeCfg_apply hW, coarseOutput, append_apply_ge _ _ _ (by omega),
          append_apply_ge _ _ _ (by omega)]
  by_cases hy : ∃ (p' : Fin (2 ^ (j + 1))) (t : Fin (s + s)), nodeWindow hT (j + 1) p' t = y
  · obtain ⟨p', t, rfl⟩ := hy
    rw [key, nodeCfg, placeCfg_apply hW']
  · simp only [not_exists] at hy
    rw [nodeCfg, placeCfg_apply_of_notMem _ hy]
    refine placeCfg_apply_of_notMem _ fun p t he => ?_
    obtain ⟨m, hm, hme⟩ := exists_nodeOffset_eq (h := h) (w := w) (Nat.le_succ j)
      (by omega : j + 1 ≤ h + 1) p.isLt t
    refine hy ⟨m, hm⟩ t (he ▸ Fin.ext ?_)
    rw [nodeWindow_val hT (by omega) hm, nodeWindow_val hT (by omega) p.isLt, hme]

/-- The configuration of depth `h + 1` read on the sites of the leaf `p` is the input of the
leaf. -/
theorem nodeCfg_comp_leafWindow (x : Fin (2 ^ (h + 1)) → Fin χ) (p : Fin (2 ^ (h + 1))) :
    nodeCfg hT ι₀ enc (h + 1) x ∘ leafWindow hT p = leafInput hT ι₀ enc p (x p) := by
  have hW := nodeWindow_injective₂ hT (le_refl (h + 1))
  have hL := leafRegWindow_injective₂ hT p
  have hleaf : ∀ t : Fin (s + s), leafWindow hT p (leafRegWindow hT p t) =
      nodeWindow hT (h + 1) p t := fun t => Fin.ext (by
    rw [leafWindow_val hT p.isLt, leafRegWindow_val, nodeWindow_val hT le_rfl p.isLt]
    simp only [nodeOffset, nodeStart, nodeStop, nodeLeaves, Nat.sub_self, pow_zero, mul_one,
      leafOffset_succ]
    have := hT.two_mul_le p p.isLt
    split_ifs <;> omega)
  funext i
  by_cases hi : ∃ t, leafRegWindow hT p t = i
  · obtain ⟨t, rfl⟩ := hi
    rw [Function.comp_apply, hleaf, nodeCfg, placeCfg_apply hW, leafInput,
      placeCfg_apply hL (fun _ => treeInput ι₀ enc (h + 1) p (x p)) 0 t]
  · simp only [not_exists] at hi
    rw [leafInput, placeCfg_apply_of_notMem _ fun _ t => hi t, Function.comp_apply, nodeCfg]
    refine placeCfg_apply_of_notMem _ fun p' t he => ?_
    have he' := congrArg Fin.val he
    rw [nodeWindow_val hT le_rfl p'.isLt, leafWindow_val hT p.isLt] at he'
    simp only [nodeOffset, nodeStart, nodeStop, nodeLeaves, Nat.sub_self, pow_zero, mul_one,
      leafOffset_succ] at he'
    have hw' := hT.two_mul_le p' p'.isLt
    have hi' := i.isLt
    have := t.isLt
    by_cases hpp : p' = p
    · subst hpp
      refine hi t (Fin.ext ?_)
      rw [leafRegWindow_val]
      split_ifs at he' ⊢ <;> omega
    · have hlen := leafLen_eq (h := h) (n := n) (w := w) p.val
      rcases Nat.lt_or_gt_of_ne (fun h' => hpp (Fin.ext h')) with hlt | hlt
      · have := leafOffset_mono (w := w) (show p'.val + 1 ≤ p.val by omega)
        rw [leafOffset_succ] at this
        split_ifs at he' <;> omega
      · have := leafOffset_mono (w := w) (show p.val + 1 ≤ p'.val by omega)
        rw [leafOffset_succ] at this
        have hlp : leafLen h n w p = w p := by rw [hlen]; split_ifs <;> omega
        split_ifs at he' <;> omega

/-! ### The amplitudes, from the leaves -/

variable {V W ι₀ enc}

private theorem unpair_two_mul {j β : ℕ} (e : Fin (2 ^ j) → (Fin 2 → Fin β))
    (p : Fin (2 ^ j)) (hp : 2 * p.val < 2 ^ (j + 1)) :
    unpair e ⟨2 * p.val, hp⟩ = (e p) 0 :=
  unpair_apply e p 0

private theorem unpair_two_mul_add_one {j β : ℕ} (e : Fin (2 ^ j) → (Fin 2 → Fin β))
    (p : Fin (2 ^ j)) (hp : 2 * p.val + 1 < 2 ^ (j + 1)) :
    unpair e ⟨2 * p.val + 1, hp⟩ = (e p) 1 :=
  unpair_apply e p 1

private theorem prod_fin_two_pow_succ {j : ℕ} (f : Fin (2 ^ (j + 1)) → ℂ) :
    ∏ p', f p' = ∏ p : Fin (2 ^ j),
      f ⟨2 * p.val, by have := p.isLt; rw [pow_succ]; omega⟩ *
        f ⟨2 * p.val + 1, by have := p.isLt; rw [pow_succ]; omega⟩ := by
  let e : Fin (2 ^ j) × Fin 2 ≃ Fin (2 ^ (j + 1)) :=
    finProdFinEquiv.trans (finCongr (pow_succ 2 j).symm)
  rw [← e.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Fin.prod_univ_two]
  congr 1 <;> congr 1 <;> ext <;> simp [e, finProdFinEquiv, Nat.add_comm]

/-- Extend the physical isometry of each leaf independently. -/
noncomputable def intervalTreeLeafGate
    (Vleaf : ∀ p : Fin (2 ^ (h + 1)), Matrix (Cfg d (leafLen h n w p)) (Fin χ) ℂ)
    (ι₀ : Fin χ → Cfg d (s + s)) (enc : Fin χ → Cfg d s)
    (p : Fin (2 ^ (h + 1))) :
    Matrix (Cfg d (leafLen h n w p)) (Cfg d (leafLen h n w p)) ℂ :=
  extUnitary (Vleaf p) (leafInput hT ι₀ enc p) id

/-- Each extended interval-dependent leaf gate is unitary. -/
theorem intervalTreeLeafGate_mem_unitary
    (Vleaf : ∀ p : Fin (2 ^ (h + 1)), Matrix (Cfg d (leafLen h n w p)) (Fin χ) ℂ)
    (ι₀ : Fin χ → Cfg d (s + s)) (enc : Fin χ → Cfg d s) (p : Fin (2 ^ (h + 1))) :
    intervalTreeLeafGate hT Vleaf ι₀ enc p ∈
      unitary (Matrix (Cfg d (leafLen h n w p)) (Cfg d (leafLen h n w p)) ℂ) :=
  extUnitary_mem_unitary _ _ _

/-- Extend a merge isometry that may depend on its vertex, using the same encoded inputs
and physical registers as the corresponding homogeneous construction. -/
noncomputable def intervalTreeNodeGate
    (Wnode : ℕ → ℕ → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ)
    (ι₀ : Fin χ → Cfg d (s + s)) (enc : Fin χ → Cfg d s) (j p : ℕ) :
    Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ :=
  extUnitary (Wnode j p) (treeInput ι₀ enc j p) (coarseOutput enc)

omit [NeZero s] in
/-- Each extended interval-dependent node gate is unitary. -/
theorem intervalTreeNodeGate_mem_unitary
    (Wnode : ℕ → ℕ → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ)
    (ι₀ : Fin χ → Cfg d (s + s)) (enc : Fin χ → Cfg d s) (j p : ℕ) :
    intervalTreeNodeGate Wnode ι₀ enc j p ∈
      unitary (Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ) :=
  extUnitary_mem_unitary _ _ _

/-- Independent physical leaf maps give their tensor product on all encoded leaf inputs.
Every output site of the original physical chain is included. -/
theorem intervalTreeLeafOp_apply_nodeCfg
    (Vleaf : ∀ p : Fin (2 ^ (h + 1)), Matrix (Cfg d (leafLen h n w p)) (Fin χ) ℂ)
    (hV : ∀ p, (Vleaf p).IsIsometry)
    (hι₀ : Function.Injective ι₀) (henc : Function.Injective enc)
    (x : Fin (2 ^ (h + 1)) → Fin χ) (τ : Cfg d n) :
    treeLeafOp hT (intervalTreeLeafGate hT Vleaf ι₀ enc) τ
        (nodeCfg hT ι₀ enc (h + 1) x) =
      ∏ p : Fin (2 ^ (h + 1)), Vleaf p (τ ∘ leafWindow hT p) (x p) := by
  classical
  have hcomm : ((List.finRange (2 ^ (h + 1))).toFinset : Set (Fin (2 ^ (h + 1)))).Pairwise
      (Function.onFun Commute fun p : Fin (2 ^ (h + 1)) =>
        ManyBody.placeAlong (X := fun _ : Fin n ↦ Fin d)
          ⟨leafWindow hT p, leafWindow_injective hT p.isLt⟩
          (intervalTreeLeafGate hT Vleaf ι₀ enc p)) :=
      fun p _ p' _ hne =>
    ManyBody.commute_placeAlong_of_disjoint _ (by
      rw [← Finset.disjoint_coe]
      simpa using disjoint_range_leafWindow hT p.isLt p'.isLt fun h' => hne (Fin.ext h')) _ _
  rw [treeLeafOp, ← Finset.noncommProd_toFinset (List.finRange _) _ hcomm
    (List.nodup_finRange _), noncommProd_placeAlong_apply (fun p : Fin (2 ^ (h + 1)) =>
      leafWindow hT p) (fun p => leafWindow_injective hT p.isLt) _ _
      (fun p _ p' _ hne => disjoint_range_leafWindow hT p.isLt p'.isLt
        fun h' => hne (Fin.ext h'))]
  have hcond : ∀ i : Fin n, (∀ k ∈ (List.finRange (2 ^ (h + 1))).toFinset,
      ∀ j : Fin (leafLen h n w k), leafWindow hT k j ≠ i) →
        τ i = nodeCfg hT ι₀ enc (h + 1) x i :=
    fun i hi => absurd hi (by
      obtain ⟨p, hp, i', hi'⟩ := exists_leafWindow_eq hT i
      simp only [List.toFinset_finRange, Finset.mem_univ, true_implies, not_forall, not_not]
      exact ⟨⟨p, hp⟩, i', hi'⟩)
  rw [ite_eq_left hcond]
  simp only [List.toFinset_finRange]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [nodeCfg_comp_leafWindow, intervalTreeLeafGate,
    extUnitary_apply (hV p) (leafInput_injective hT hι₀ henc p) Function.injective_id]
  exact Function.injective_id.extend_apply _ _ _

/-- The leaves applied to the inputs of depth `h + 1` give the product of the isometries of the
leaves. -/
theorem treeLeafOp_apply_nodeCfg (hV : ∀ m, s ≤ m → (V m).IsIsometry)
    (hι₀ : Function.Injective ι₀) (henc : Function.Injective enc)
    (x : Fin (2 ^ (h + 1)) → Fin χ) (τ : Cfg d n) :
    treeLeafOp hT (treeLeafGate hT V ι₀ enc) τ (nodeCfg hT ι₀ enc (h + 1) x) =
      ∏ p : Fin (2 ^ (h + 1)), V (leafLen h n w p) (τ ∘ leafWindow hT p) (x p) :=
  intervalTreeLeafOp_apply_nodeCfg hT (fun p => V (leafLen h n w p))
    (fun p => hV _ (by have := two_mul_le_leafLen hT p.isLt; omega))
    hι₀ henc x τ

/-- A vertex-dependent tree contracts to its recursively specified amplitudes. The
amplitudes are read on the entire output configuration, so interval lengths and embeddings
do not need to be homogeneous. The hypotheses give only the local leaf and binary
factorizations; there is no assumed equality with the final gate product.
Source: the coefficient identity underlying arXiv:2307.01696, eq. (16). -/
theorem intervalTreeLevelsOp_apply_nodeCfg
    (Vleaf : ∀ p : Fin (2 ^ (h + 1)), Matrix (Cfg d (leafLen h n w p)) (Fin χ) ℂ)
    (Wnode : ℕ → ℕ → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ)
    (F : ℕ → ℕ → Cfg d n → Fin χ → ℂ)
    (hV : ∀ p, (Vleaf p).IsIsometry)
    (hW : ∀ j, j ≤ h → ∀ p : Fin (2 ^ j), (Wnode j p).IsIsometry)
    (hleaf : ∀ (p : Fin (2 ^ (h + 1))) τ x,
      F (h + 1) p τ x = Vleaf p (τ ∘ leafWindow hT p) x)
    (hsplit : ∀ j, j ≤ h → ∀ (p : Fin (2 ^ j)) τ x,
      F j p τ x = ∑ e : Fin 2 → Fin χ,
        F (j + 1) (2 * p) τ (e 0) *
          F (j + 1) (2 * p + 1) τ (e 1) * Wnode j p e x)
    (hι₀ : Function.Injective ι₀) (henc : Function.Injective enc) :
    ∀ k j, j + k = h + 1 → ∀ (x : Fin (2 ^ j) → Fin χ) (τ : Cfg d n),
      (treeLeafOp hT (intervalTreeLeafGate hT Vleaf ι₀ enc) *
          treeLevelsOp hT (intervalTreeNodeGate Wnode ι₀ enc) j k) τ
        (nodeCfg hT ι₀ enc j x) = ∏ p : Fin (2 ^ j), F j p τ (x p)
  | 0, j, hj, x, τ => by
    obtain rfl : j = h + 1 := by omega
    rw [treeLevelsOp, Matrix.mul_one, intervalTreeLeafOp_apply_nodeCfg hT Vleaf hV hι₀ henc]
    exact Finset.prod_congr rfl fun p _ => (hleaf p τ (x p)).symm
  | k + 1, j, hj, x, τ => by
    classical
    have hjh : j ≤ h := by omega
    have ih := intervalTreeLevelsOp_apply_nodeCfg Vleaf Wnode F hV hW hleaf hsplit
      hι₀ henc k (j + 1) (by omega)
    rw [treeLevelsOp_succ', ← Matrix.mul_assoc, Matrix.mul_apply]
    have hlayer : ∀ c : Cfg d n, treeLevelOp hT (intervalTreeNodeGate Wnode ι₀ enc) j c
        (nodeCfg hT ι₀ enc j x) =
        Function.extend (fun e : Fin (2 ^ j) → (Fin 2 → Fin χ) =>
          placeCfg (fun p : Fin (2 ^ j) => nodeWindow hT j p)
            fun p => coarseOutput enc (e p))
          (fun e => ∏ p : Fin (2 ^ j), Wnode j p (e p) (x p)) 0 c := fun c => by
      rw [treeLevelOp, dite_eq_left (by omega)]
      exact list_prod_placeAlong_placeCfg (nodeWindow_injective₂ hT (by omega)) _
        (fun p => treeInput ι₀ enc j p) (fun _ => coarseOutput enc)
        (fun _ => coarseOutput_injective henc) _ (fun p c z =>
          extUnitary_apply (hW j hjh p) (treeInput_injective hι₀ henc j p)
            (coarseOutput_injective henc) c z) x c
    simp_rw [hlayer]
    have hinjo : Function.Injective fun e : Fin (2 ^ j) → (Fin 2 → Fin χ) =>
        placeCfg (d := d) (fun p : Fin (2 ^ j) => nodeWindow hT j p)
          fun p => coarseOutput enc (e p) := fun e e' he =>
      funext fun p => coarseOutput_injective henc
        (congrFun (placeCfg_injective (nodeWindow_injective₂ hT (by omega)) he) p)
    rw [sum_extend_zero hinjo _ (fun c v =>
      (treeLeafOp hT (intervalTreeLeafGate hT Vleaf ι₀ enc) *
        treeLevelsOp hT (intervalTreeNodeGate Wnode ι₀ enc) (j + 1) k) τ c * v)
      fun _ => mul_zero _]
    simp_rw [placeCfg_coarseOutput_eq_nodeCfg hT ι₀ enc hjh, ih]
    simp_rw [prod_fin_two_pow_succ, ← Finset.prod_mul_distrib, unpair_two_mul,
      unpair_two_mul_add_one]
    rw [← Fintype.prod_sum (fun (p : Fin (2 ^ j)) (b : Fin 2 → Fin χ) =>
      F (j + 1) (2 * p) τ (b 0) *
        F (j + 1) (2 * p + 1) τ (b 1) * Wnode j p b (x p))]
    exact Finset.prod_congr rfl fun p _ => (hsplit j hjh p τ (x p)).symm

/-- The full placed product implements the root amplitudes on every encoded input, for
independently chosen isometric leaves and vertex maps obeying the displayed local
factorizations. This equality specifies all physical output sites, including scratch sites.
Source: arXiv:2307.01696, eq. (16), with position-dependent maps. -/
theorem intervalTreeOp_apply
    (Vleaf : ∀ p : Fin (2 ^ (h + 1)), Matrix (Cfg d (leafLen h n w p)) (Fin χ) ℂ)
    (Wnode : ℕ → ℕ → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ)
    (F : ℕ → ℕ → Cfg d n → Fin χ → ℂ)
    (hV : ∀ p, (Vleaf p).IsIsometry)
    (hW : ∀ j, j ≤ h → ∀ p : Fin (2 ^ j), (Wnode j p).IsIsometry)
    (hleaf : ∀ (p : Fin (2 ^ (h + 1))) τ x,
      F (h + 1) p τ x = Vleaf p (τ ∘ leafWindow hT p) x)
    (hsplit : ∀ j, j ≤ h → ∀ (p : Fin (2 ^ j)) τ x,
      F j p τ x = ∑ e : Fin 2 → Fin χ,
        F (j + 1) (2 * p) τ (e 0) *
          F (j + 1) (2 * p + 1) τ (e 1) * Wnode j p e x)
    (hι₀ : Function.Injective ι₀) (henc : Function.Injective enc)
    (x : Fin χ) (τ : Cfg d n) :
    (treeLeafOp hT (intervalTreeLeafGate hT Vleaf ι₀ enc) *
        treeLevelsOp hT (intervalTreeNodeGate Wnode ι₀ enc) 0 (h + 1)) τ
      (placeCfg (fun p : Fin (2 ^ 0) => nodeWindow hT 0 p) fun _ => ι₀ x) = F 0 0 τ x := by
  have h0 := intervalTreeLevelsOp_apply_nodeCfg hT Vleaf Wnode F hV hW hleaf hsplit
    hι₀ henc (h + 1) 0 (by omega) (fun _ => x) τ
  have hcfg : nodeCfg hT ι₀ enc 0 (fun _ => x) =
      placeCfg (fun p : Fin (2 ^ 0) => nodeWindow hT 0 p) fun _ => ι₀ x := by
    simp only [nodeCfg, treeInput, ↓reduceIte]
  rw [← hcfg, h0, Finset.prod_eq_single (0 : Fin (2 ^ 0))
    (fun b _ hb => absurd (Fin.ext (by have := b.isLt; simp at this; omega)) hb) (by simp)]
  simp only [Fin.val_zero]

omit [NeZero d] [NeZero s] in
private theorem treeMap_congr {L L' : ℕ} (hL : L = L') (τ : Cfg d L) (τ' : Cfg d L')
    (hτ : ∀ i : Fin L, τ i = τ' (Fin.cast hL i)) (x : Fin χ) :
    V L τ x = V L' τ' x := by
  subst hL
  congr 1
  funext i
  exact hτ i

/-- **The tree from the leaves.** After the leaves and the depths `h, …, j`, the amplitude of
the configuration `τ` on the inputs `x p` of the nodes of depth `j` is the product of the
isometries `V_{ℓ_{j,p}}` of the nodes.

arXiv:2307.01696, eq. (16), with `V_{ℓ₁+ℓ₂} = (V_{ℓ₁} ⊗ V_{ℓ₂}) W` at every node. -/
theorem treeLevelsOp_apply_nodeCfg (hV : ∀ m, s ≤ m → (V m).IsIsometry)
    (hW : ∀ m₁ m₂, s ≤ m₁ → s ≤ m₂ → (W m₁ m₂).IsIsometry)
    (hsplit : ∀ {m₁ m₂ m : ℕ}, s ≤ m₁ → s ≤ m₂ → (hm : m₁ + m₂ = m) →
      ∀ (τ : Cfg d m) (x : Fin χ), V m τ x =
        ∑ e, V m₁ (fun i => τ ⟨i.val, by omega⟩) (e 0) *
          V m₂ (fun i => τ ⟨m₁ + i.val, by omega⟩) (e 1) * W m₁ m₂ e x)
    (hι₀ : Function.Injective ι₀) (henc : Function.Injective enc) :
    ∀ k j, j + k = h + 1 → ∀ (x : Fin (2 ^ j) → Fin χ) (τ : Cfg d n),
      (treeLeafOp hT (treeLeafGate hT V ι₀ enc) *
          treeLevelsOp hT (treeNodeGate (h := h) (n := n) (w := w) W ι₀ enc) j k) τ
        (nodeCfg hT ι₀ enc j x) =
      ∏ p : Fin (2 ^ j), V (nodeLen h n w j p) (segCfg hT j p τ) (x p) := by
  refine intervalTreeLevelsOp_apply_nodeCfg hT (fun p => V (leafLen h n w p))
    (fun j p => W (nodeLen h n w (j + 1) (2 * p)) (nodeLen h n w (j + 1) (2 * p + 1)))
    (fun j p τ x => V (nodeLen h n w j p) (segCfg hT j p τ) x)
    (fun p => hV _ (by have := two_mul_le_leafLen hT p.isLt; omega))
    (fun j hjh p => hW _ _
      (by
        have := two_mul_le_nodeLen hT (by omega : j + 1 ≤ h + 1)
          (show 2 * p.val < 2 ^ (j + 1) by have := p.isLt; rw [pow_succ]; omega)
        omega)
      (by
        have := two_mul_le_nodeLen hT (by omega : j + 1 ≤ h + 1)
          (show 2 * p.val + 1 < 2 ^ (j + 1) by have := p.isLt; rw [pow_succ]; omega)
        omega))
    (fun p τ x => by
      refine treeMap_congr rfl _ _ (fun i => ?_) _
      simp only [segCfg, Fin.cast_eq_self]
      congr 1
      refine Fin.ext ?_
      simp only [nodeStart, nodeLeaves, Nat.sub_self, pow_zero, mul_one]
      rfl)
    (fun j hjh p τ x => by
      have hp1 : 2 * p.val < 2 ^ (j + 1) := by have := p.isLt; rw [pow_succ]; omega
      have hleft : s ≤ nodeLen h n w (j + 1) (2 * p) := by
        have := two_mul_le_nodeLen hT (by omega : j + 1 ≤ h + 1) hp1; omega
      have hright : s ≤ nodeLen h n w (j + 1) (2 * p + 1) := by
        have := two_mul_le_nodeLen hT (by omega : j + 1 ≤ h + 1)
          (show 2 * p.val + 1 < 2 ^ (j + 1) by have := p.isLt; rw [pow_succ]; omega)
        omega
      rw [hsplit hleft hright (nodeLen_two_mul_add hT hjh p.isLt)]
      refine Finset.sum_congr rfl fun e _ => ?_
      have e1 := nodeStart_two_mul (w := w) hjh p.val
      have e3 := nodeStop_two_mul (h := h) (w := w) j p.val
      have c1 := nodeStart_add_le hT (by omega : j + 1 ≤ h + 1) hp1
      have hn1 : nodeLen h n w (j + 1) (2 * p) =
          nodeStart h w (j + 1) (2 * p + 1) - nodeStart h w j p := by
        simp only [nodeLen, show ¬ (2 * p.val + 1 = 2 ^ (j + 1)) by rw [pow_succ]; omega,
          ↓reduceIte, e1, e3]
      refine congrArg₂ _ (congrArg₂ _ (congrArg (fun z => V _ z _) (funext fun i => ?_))
        (congrArg (fun z => V _ z _) (funext fun i => ?_))) rfl
      · simp only [segCfg]; congr 1; exact Fin.ext (by simp only [e1])
      · simp only [segCfg]; congr 1; refine Fin.ext ?_; simp only; rw [hn1]; congr 1; omega)
    hι₀ henc

/-- The tree of register unitaries implements the isometry of the block on every encoded
root input. The leaf maps and merge maps are isometries for lengths at least `s` and obey
`V_{l+r} = (V_l ⊗ V_r) W_{l,r}`. All output sites are specified in the equality.

Source: arXiv:2307.01696, eqs. (11) and (16). -/
theorem treeBlockOp_apply (hV : ∀ m, s ≤ m → (V m).IsIsometry)
    (hW : ∀ m₁ m₂, s ≤ m₁ → s ≤ m₂ → (W m₁ m₂).IsIsometry)
    (hsplit : ∀ {m₁ m₂ m : ℕ}, s ≤ m₁ → s ≤ m₂ → (hm : m₁ + m₂ = m) →
      ∀ (τ : Cfg d m) (x : Fin χ), V m τ x =
        ∑ e, V m₁ (fun i => τ ⟨i.val, by omega⟩) (e 0) *
          V m₂ (fun i => τ ⟨m₁ + i.val, by omega⟩) (e 1) * W m₁ m₂ e x)
    (hι₀ : Function.Injective ι₀) (henc : Function.Injective enc) (x : Fin χ)
    (τ : Cfg d n) :
    treeBlockOp hT V W ι₀ enc τ
      (placeCfg (fun p : Fin (2 ^ 0) => nodeWindow hT 0 p) fun _ => ι₀ x) =
      V n τ x := by
  have h0 := treeLevelsOp_apply_nodeCfg hT hV hW hsplit hι₀ henc
    (h + 1) 0 (by omega) (fun _ => x) τ
  have hcfg : nodeCfg hT ι₀ enc 0 (fun _ => x) =
      placeCfg (fun p : Fin (2 ^ 0) => nodeWindow hT 0 p) fun _ => ι₀ x := by
    simp only [nodeCfg, treeInput, ↓reduceIte]
  rw [treeBlockOp, ← hcfg, h0, Finset.prod_eq_single (0 : Fin (2 ^ 0))
    (fun b _ hb => absurd (Fin.ext (by have := b.isLt; simp at this; omega)) hb) (by simp)]
  have hlen : nodeLen h n w 0 (0 : Fin (2 ^ 0)) = n := by
    simp [nodeLen, nodeStart, leafOffset]
  refine treeMap_congr hlen _ _ (fun i => ?_) x
  simp only [segCfg]
  congr 1
  refine Fin.ext ?_
  simp only [Fin.val_cast]
  have hi : i.val < n := by have := i.isLt; omega
  simp [nodeStart, leafOffset, Nat.mod_eq_of_lt hi]

end State

end MPSPreparation

end

section

open Matrix MPSTensor
open scoped BigOperators
open QuantumCircuit

namespace MPSPreparation

/-- Arbitrary position-dependent unitary node and leaf maps on disjoint binary layouts
have a coherent measurement implementation of depth `C (h + 1)`. The scalar of each outcome
history is independent of the admissible input, hence is shared by coherent sectors.
Source: arXiv:2307.01696, "Tree-RG circuit with measurements". -/
theorem exists_rounds_blockLayerOp_treeUnitaryOp (d s c : ℕ) [NeZero d] [NeZero s] :
    ∃ C : ℕ, ∀ (h : ℕ) {M N : ℕ} [NeZero N] (ℓ : Fin M → ℕ) (hN : ∑ b, ℓ b = N)
      (w : Fin M → ℕ → ℕ) (hT : ∀ b, IsTreeLayout h s (ℓ b) (w b)),
      (∀ b (p : Fin (2 ^ (h + 1))), leafLen h (ℓ b) (w b) p ≤ c) →
      ∀ (X : Fin M → ℕ → ℕ → Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ)
        (U : ∀ b (p : Fin (2 ^ (h + 1))),
          Matrix (Cfg d (leafLen h (ℓ b) (w b) p))
            (Cfg d (leafLen h (ℓ b) (w b) p)) ℂ),
      (∀ b j p, X b j p ∈ unitary (Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ)) →
      (∀ b (p : Fin (2 ^ (h + 1))), U b p ∈ unitary (Matrix (Cfg d (leafLen h (ℓ b) (w b) p))
        (Cfg d (leafLen h (ℓ b) (w b) p)) ℂ)) →
      ∃ R : Circuit (Geometry.ring N) KrausGate (ManyBody.Qudits (Fin N) d)
          (ManyBody.Qudits (Fin N) d),
        R.Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement ∧ R.depth ≤ C * (h + 1) ∧
        R.IsImplementationOn KrausGate.ev {v | IsZeroOn (treeCentralSites h s hN w) v}
          (blockLayerOp hN fun b =>
            treeLeafOp (hT b) (U b) * treeLevelsOp (hT b) (X b) 0 (h + 1)) ∧
        ∀ m : R.Index, ∃ a : ℂ,
          ∀ v, IsZeroOn (treeCentralSites h s hN w) v →
            R.kraus KrausGate.ev m *ᵥ v =
              a • ((blockLayerOp hN fun b =>
                treeLeafOp (hT b) (U b) * treeLevelsOp (hT b) (X b) 0 (h + 1)) *ᵥ v) := by
  classical
  have hs : 1 ≤ s := NeZero.pos s
  have : NeZero (s + s) := ⟨by omega⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ X : Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ,
      X ∈ unitary (Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ) →
        IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (s + s))) K X :=
    ⟨_, fun X hX ↦ isGateProduct_pathGraph_unitaryGateCount hX⟩
  have hleaf : ∀ n : Fin (c + 1), ∃ K' : ℕ, 2 ≤ n.val →
      ∀ X ∈ unitary (Matrix (Cfg d n) (Cfg d n) ℂ),
        IsGateProduct (Geometry.graph (SimpleGraph.pathGraph n)) K' X := fun n => by
    by_cases hn : 2 ≤ n.val
    · have : NeZero n.val := ⟨by omega⟩
      exact ⟨_, fun _ X hX ↦ isGateProduct_pathGraph_unitaryGateCount hX⟩
    · exact ⟨0, fun h' => absurd h' hn⟩
  choose Kl hKl using hleaf
  refine ⟨4 * s + K + ∑ n, Kl n,
    fun h {M N} _ ℓ hN w hT hbound X U hnode hleafU => ?_⟩
  obtain ⟨R₁, hR₁f, hR₁d, hR₁E⟩ := exists_rounds_blockLayerOp_treeLevelsOp (hN := hN) (hT := hT)
    (X := X) (K := K) fun b j p => hK _ (hnode b j p)
  obtain ⟨u, -, hud, huop⟩ := isUnitaryCircuitOn_blockLayerOp_treeLeafOp (hN := hN) (hT := hT) U
    (K := ∑ n, Kl n) fun b p => by
      have h1 := two_mul_le_leafLen (hT b) p.isLt
      have h2 := hbound b p
      exact (hKl ⟨_, (by omega : leafLen h (ℓ b) (w b) p < c + 1)⟩
        (by simp only; omega) _ (hleafU b p)).mono
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hleafR : u.toCircuit.IsImplementationOn KrausGate.ev Set.univ
      (blockLayerOp hN fun b => treeLeafOp (hT b) (U b)) := by
    rw [← huop]
    exact u.isImplementationOn _
  have hall : (R₁.comp u.toCircuit).IsImplementationOn KrausGate.ev
      {v | IsZeroOn (treeCentralSites h s hN w) v}
      (blockLayerOp hN fun b =>
        treeLeafOp (hT b) (U b) * treeLevelsOp (hT b) (X b) 0 (h + 1)) := by
    have := hR₁E.comp hleafR fun _ _ => trivial
    simpa only [← blockLayerOp_mul] using this
  have hunitary : (blockLayerOp hN fun b =>
      treeLeafOp (hT b) (U b) * treeLevelsOp (hT b) (X b) 0 (h + 1)) ∈
      unitary (Matrix (Cfg d N) (Cfg d N) ℂ) := by
    rw [blockLayerOp_eq_list_prod]
    apply Submonoid.list_prod_mem
    intro Z hZ
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hZ
    exact ManyBody.placeAlong_mem_unitaryGroup _
      (treeLeafOp_mul_treeLevelsOp_mem_unitary (hT b) (X b) (U b) (hnode b) (hleafU b))
  refine ⟨R₁.comp u.toCircuit, hR₁f.comp _ (u.forall_isUnitary.mono fun _ hK ↦ Or.inl hK),
    ?_, hall, ?_⟩
  · have hu : u.toCircuit.depth ≤ ∑ n, Kl n := hud
    refine (Circuit.depth_comp _ _).trans ?_
    nlinarith only [hR₁d, hu]
  · exact fun m => hall.exists_smul_of_isometry
      (E := zeroOnSubmodule (treeCentralSites h s hN w))
      (Matrix.mem_unitaryGroup_iff'.mp hunitary) m

/-- Trees on arbitrary disjoint blocks are implemented by measurement circuits of depth
`C (h + 1)`, where `C` depends only on the physical dimension, register width and leaf bound.
The circuit acts simultaneously on all inputs having zero at the interior scratch sites, with an
outcome scalar independent of the input.

Source: arXiv:2307.01696, "Tree-RG circuit with measurements". -/
theorem exists_rounds_blockLayerOp_treeBlockOp (d s c : ℕ) [NeZero d] [NeZero s] :
    ∃ C : ℕ, ∀ {χ : ℕ} (V : (m : ℕ) → Matrix (Cfg d m) (Fin χ) ℂ)
      (W : ℕ → ℕ → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ)
      (h : ℕ) {M N : ℕ} [NeZero N] (ℓ : Fin M → ℕ) (hN : ∑ b, ℓ b = N)
      (w : Fin M → ℕ → ℕ) (hT : ∀ b, IsTreeLayout h s (ℓ b) (w b)),
      (∀ b (p : Fin (2 ^ (h + 1))), leafLen h (ℓ b) (w b) p ≤ c) →
      ∀ (ι₀ : Fin M → Fin χ → Cfg d (s + s)) (enc : Fin χ → Cfg d s),
      ∃ R : Circuit (Geometry.ring N) KrausGate (ManyBody.Qudits (Fin N) d)
          (ManyBody.Qudits (Fin N) d),
        R.Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement ∧ R.depth ≤ C * (h + 1) ∧
        R.IsImplementationOn KrausGate.ev {v | IsZeroOn (treeCentralSites h s hN w) v}
          (blockLayerOp hN fun b => treeBlockOp (hT b) V W (ι₀ b) enc) ∧
        ∀ m : R.Index, ∃ a : ℂ,
          ∀ v, IsZeroOn (treeCentralSites h s hN w) v →
            R.kraus KrausGate.ev m *ᵥ v =
              a • ((blockLayerOp hN fun b => treeBlockOp (hT b) V W (ι₀ b) enc) *ᵥ v) := by
  obtain ⟨C, hC⟩ := exists_rounds_blockLayerOp_treeUnitaryOp d s c
  refine ⟨C, fun {χ} V W h {M N} _ ℓ hN w hT hbound ι₀ enc => ?_⟩
  simpa only [treeBlockOp] using
    hC h ℓ hN w hT hbound
      (fun b => treeNodeGate (h := h) (n := ℓ b) (w := w b) W (ι₀ b) enc)
      (fun b => treeLeafGate (hT b) V (ι₀ b) enc)
      (fun b j p => treeNodeGate_mem_unitary W (ι₀ b) enc j p)
      (fun b p => treeLeafGate_mem_unitary (hT b) V (ι₀ b) enc p)

end MPSPreparation

end

end UnequalRegisterTreeState

section SupportedTreePreparation

/-!
## Coherent measurement implementations of supported polar trees

The polar factors of a tensor injective on a common set of virtual pairs admit a physical
measurement implementation with depth proportional to the height of a bounded-leaf tree.
The coordinate inclusion of the support is fixed before the block lengths. One choice of
gates works for all support labels and all their superpositions, including different sectors.

The resource model counts the layers of nearest-neighbor gates of a measurement circuit.
Measurement outcomes and on-site corrections are those of the register teleportation protocol;
no branch is post-selected.

Source: arXiv:2307.01696, eq. (16), "Tree-RG circuit with measurements", and
"Long-range MPS using measurements".

### References

* arXiv:2307.01696, "Tree-RG circuit with measurements" and
  "Long-range MPS using measurements".
-/

open Matrix MPSTensor
open scoped BigOperators
open QuantumCircuit

namespace MPSPreparation

/-- The physical register tree implements the polar factor on every supported input
simultaneously, including coherent superpositions of distinct canonical sectors. -/
theorem treeBlockOp_apply_supportedCfgPolarIso {d D χ s h n : ℕ} [NeZero d] [NeZero s]
    {w : ℕ → ℕ} (hT : IsTreeLayout h s n w) (A : MPSTensor d D)
    (e : Fin χ ↪ Fin (D * D))
    (hinj : ∀ m, s ≤ m →
      IsInjectiveOn (Kraus.block A m) (Set.range (virtualPairEquiv D ∘ e)))
    {ι₀ : Fin χ → Cfg d (s + s)} {enc : Fin χ → Cfg d s}
    (hι₀ : Function.Injective ι₀) (henc : Function.Injective enc)
    (x : Fin χ) (τ : Cfg d n) :
    treeBlockOp hT (supportedCfgPolarIso A e) (supportedMergeIso A e) ι₀ enc τ
      (placeCfg (fun p : Fin (2 ^ 0) => nodeWindow hT 0 p) fun _ => ι₀ x) =
        polarIsoMatrix (Kraus.block A n) τ (e x) := by
  exact treeBlockOp_apply hT (fun m hm => isIsometry_supportedCfgPolarIso (hinj m hm))
    (fun m₁ m₂ hm₁ hm₂ => isIsometry_supportedMergeIso (hinj m₁ hm₁) (hinj m₂ hm₂)
      (hinj _ (by omega)))
    (fun hm₁ hm₂ hn τ x => supportedCfgPolarIso_split (hinj _ hm₁) (hinj _ hm₂) hn τ x)
    hι₀ henc x τ

/-- Supported polar trees on all blocks are implemented by a measurement circuit with one
constant fixed before the tensor, tree height, block lengths and supported input vector.
The branch scalar is independent of that vector, and the full physical output is specified.

Source: arXiv:2307.01696, the two paragraphs on tree preparation with measurements and
long-range MPS. This is the supported-tree step, not a canonicalization theorem. -/
theorem exists_rounds_blockLayerOp_supportedPolarTree (d s c : ℕ) [NeZero d] [NeZero s] :
    ∃ C : ℕ, ∀ {D χ : ℕ} (A : MPSTensor d D) (e : Fin χ ↪ Fin (D * D)),
      (∀ m, s ≤ m →
        IsInjectiveOn (Kraus.block A m) (Set.range (virtualPairEquiv D ∘ e))) →
      ∀ (h : ℕ) {M N : ℕ} [NeZero N] (ℓ : Fin M → ℕ) (hN : ∑ b, ℓ b = N)
        (w : Fin M → ℕ → ℕ) (hT : ∀ b, IsTreeLayout h s (ℓ b) (w b)),
        (∀ b (p : Fin (2 ^ (h + 1))), leafLen h (ℓ b) (w b) p ≤ c) →
        ∀ (ι₀ : Fin M → Fin χ → Cfg d (s + s)) (enc : Fin χ → Cfg d s),
        (∀ b, Function.Injective (ι₀ b)) → Function.Injective enc →
        ∃ (U : ∀ b, Matrix (Cfg d (ℓ b)) (Cfg d (ℓ b)) ℂ)
          (R : Circuit (Geometry.ring N) KrausGate (ManyBody.Qudits (Fin N) d)
            (ManyBody.Qudits (Fin N) d)),
          R.Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement ∧ R.depth ≤ C * (h + 1) ∧
          R.IsImplementationOn KrausGate.ev
            {v | IsZeroOn (treeCentralSites h s hN w) v} (blockLayerOp hN U) ∧
          (∀ m : R.Index, ∃ a : ℂ,
            ∀ v, IsZeroOn (treeCentralSites h s hN w) v →
              R.kraus KrausGate.ev m *ᵥ v = a • ((blockLayerOp hN U) *ᵥ v)) ∧
          ∀ b x τ, U b τ
            (placeCfg (fun p : Fin (2 ^ 0) => nodeWindow (hT b) 0 p) fun _ => ι₀ b x) =
              polarIsoMatrix (Kraus.block A (ℓ b)) τ (e x) := by
  obtain ⟨C, hC⟩ := exists_rounds_blockLayerOp_treeBlockOp d s c
  refine ⟨C, fun {D χ} A e hinj h {M N} _ ℓ hN w hT hbound ι₀ enc hι₀ henc => ?_⟩
  obtain ⟨R, hRf, hRd, himpl, hscalar⟩ := hC (supportedCfgPolarIso A e) (supportedMergeIso A e)
    h ℓ hN w hT hbound ι₀ enc
  exact ⟨fun b => treeBlockOp (hT b) (supportedCfgPolarIso A e)
      (supportedMergeIso A e) (ι₀ b) enc,
    R, hRf, hRd, himpl, hscalar, fun b x τ =>
      treeBlockOp_apply_supportedCfgPolarIso (hT b) A e hinj (hι₀ b) henc x τ⟩

end MPSPreparation

end SupportedTreePreparation
