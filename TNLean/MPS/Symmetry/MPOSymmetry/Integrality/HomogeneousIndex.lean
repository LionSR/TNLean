/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.SpectralRigidity
public import Mathlib.Analysis.Real.Pi.Irrational

/-!
# The index of a symmetry that mixes with lattice translations

A translation by `k` sites has index `k`. The operators `O_a` of a matrix product operator symmetry
with fusion up to translations need not be invertible, but they still carry an index: there is
exactly one function `ind` on the labels with
`ind a + ind b = s + ind c` whenever `T^s O_c` is a channel of `O_a O_b`, and its values are
rational. In particular all channels of a product have the same index, and a label occurs in a
product with a single translation. For the Kramers–Wannier duality the index is one half in
absolute value.

At every phase `ω` the eigenspace `W` of the Casimir element for the global dimension is invariant
under the fusion algebra, because the Casimir element is central. On `W` the operators `Λ_a / d_a`
are isometries, and a product of two of them is a convex combination of the isometries
`ω^s Λ_c / d_c`, so it equals each of them. The determinants on `W` at a phase of infinite order
then determine the index.

## Main results

* `MPOTensor.IsRegularFamily.casimir_mul_comm`: the Casimir element is central.
* `MPOTensor.IsMPOFusionUpToTranslation.mul_mulVec_eq_of_channel`.
* `MPOTensor.IsMPOFusionUpToTranslation.existsUnique_index`: the index.
* `MPOTensor.IsMPOFusionUpToTranslation.shift_eq`: one translation for each channel.
* `MPOTensor.IsMPOFusionUpToTranslation.IsIndex.add_dual`: the index of the dual label.
-/

@[expose] public section

open MPTensor MPSTensor

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

/-- Some complex phase has infinite order. -/
theorem Circle.exists_forall_zpow_eq_one : ∃ ω : Circle, ∀ k : ℤ, ω ^ k = 1 → k = 0 := by
  refine ⟨Circle.exp 1, fun k hk => ?_⟩
  rw [← Circle.exp_intCast_mul, mul_one, Circle.exp_eq_one] at hk
  obtain ⟨m, hm⟩ := hk
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa using hm
  · have hm1 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    refine absurd ⟨(k / (2 * m) : ℚ), ?_⟩ irrational_pi
    push_cast
    rw [hm]
    field_simp

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Casimir element is central.** -/
theorem IsRegularFamily.casimir_mul_comm {Λ : ι → Matrix ι ι ℂ} {e : ι} {dual : ι → ι} {u : ι → ℂ}
    (h : IsRegularFamily Λ e dual u) (a : ι) : casimir Λ * Λ a = Λ a * casimir Λ := by
  have h1 : ∀ b, (Λ a)ᴴ * Λ b = ∑ c, (Λ a)ᴴ c b • Λ c := fun b => by
    rw [h.conjTranspose, Matrix.smul_mul, h.mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [smul_smul, Matrix.smul_apply, smul_eq_mul]
  have h2 : ∀ b, (Λ b)ᴴ * Λ a = ∑ c, Λ a b c • (Λ c)ᴴ := fun b => by
    have := congrArg Matrix.conjTranspose (h1 b)
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sum] using this
  simp only [casimir, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc, h2]
  simp only [← Matrix.mul_assoc, h.mul, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact Finset.sum_comm

namespace IsMPOFusionUpToTranslation

variable {d : ℕ} {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)}
  {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι} {s : ∀ a b c, Fin (N a b c) → ℤ} {r : ι → ℤ}

/-- The eigenspace of the Casimir element at the phase `ω` for the global dimension. -/
noncomputable def extremalSpace (s : ∀ a b c, Fin (N a b c) → ℤ) (ω : Circle) :
    Submodule ℂ (ι → ℂ) :=
  Module.End.eigenspace (casimir (phaseMatrix s ω)).mulVecLin
    ((∑ a, perronFrobeniusDim N a ^ 2 : ℝ) : ℂ)

theorem mem_extremalSpace {ω : Circle} {v : ι → ℂ} : v ∈ extremalSpace s ω ↔
    casimir (phaseMatrix s ω) *ᵥ v = ((∑ a, perronFrobeniusDim N a ^ 2 : ℝ) : ℂ) • v := by
  rw [extremalSpace, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem extremalSpace_ne_bot (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    (ω : Circle) : extremalSpace s ω ≠ ⊥ := by
  have hz := h.sum_sq_mem_casimirNodes_phaseMatrix hd ω
  rwa [mem_casimirNodes, ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_mulVecLin,
    ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz

/-- The extremal space is invariant under the fusion algebra. -/
theorem mulVec_mem_extremalSpace (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    {ω : Circle} (a : ι) {v : ι → ℂ} (hv : v ∈ extremalSpace s ω) :
    phaseMatrix s ω a *ᵥ v ∈ extremalSpace s ω := by
  rw [mem_extremalSpace] at hv ⊢
  rw [Matrix.mulVec_mulVec, (h.isRegularFamily_phaseMatrix hd ω).casimir_mul_comm,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

/-- On the extremal space `Λ_a / d_a` is an isometry. -/
theorem norm_mulVec_of_mem_extremalSpace (h : IsMPOFusionUpToTranslation O N e dual s r)
    (hd : 1 < d) {ω : Circle} (a : ι) {v : ι → ℂ} (hv : v ∈ extremalSpace s ω) :
    ‖WithLp.toLp 2 (phaseMatrix s ω a *ᵥ v)‖ =
      perronFrobeniusDim N a * ‖WithLp.toLp 2 v‖ := by
  have hR := h.isRegularFamily_phaseMatrix hd ω
  have hpos := h.isFusionRing.perronFrobeniusDim_pos
  have hadj : ∀ b, ‖WithLp.toLp 2 ((phaseMatrix s ω b)ᴴ *ᵥ v)‖ =
      ‖WithLp.toLp 2 (phaseMatrix s ω (dual b) *ᵥ v)‖ := fun b => by
    rw [hR.conjTranspose, Matrix.smul_mulVec, WithLp.toLp_smul, norm_smul, Circle.norm_coe, one_mul]
  have hle := h.norm_phaseMatrix_mulVec_le hd ω
  -- `Λ_b Λ_b† v = d_b² v` by equality in the triangle inequality
  have h1 := eq_smul_of_sum_eq_of_norm_le (v := WithLp.toLp 2 v)
    (x := fun b => WithLp.toLp 2 (phaseMatrix s ω b *ᵥ ((phaseMatrix s ω b)ᴴ *ᵥ v)))
    (t := fun b => perronFrobeniusDim N b ^ 2) (fun b => ?_) ?_ (dual a)
  · have h2 := congrArg norm h1
    have h3 := hle (dual a) ((phaseMatrix s ω (dual a))ᴴ *ᵥ v)
    rw [h2, norm_smul, Complex.norm_real, norm_pow, Real.norm_of_nonneg (hpos _).le, sq, mul_assoc,
      hadj, h.isFusionRing.dual_dual] at h3
    refine le_antisymm (hle a v) ?_
    have h4 := le_of_mul_le_mul_left h3 (hpos _)
    rwa [h.isFusionRing.perronFrobeniusDim_dual] at h4
  · refine (hle b _).trans ?_
    rw [hadj, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hpos b).le
    simpa only [h.isFusionRing.perronFrobeniusDim_dual] using hle (dual b) v
  · rw [← WithLp.toLp_sum, ← WithLp.toLp_smul, ← mem_extremalSpace.1 hv, casimir,
      Matrix.sum_mulVec]
    simp only [Matrix.mulVec_mulVec]

/-- **All channels of a product act alike.** If `T^k O_c` is a channel of `O_a O_b`, then on the
extremal space `ω^k Λ_c / d_c = (Λ_a / d_a) (Λ_b / d_b)`. -/
theorem mul_mulVec_eq_of_channel (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    {ω : Circle} {v : ι → ℂ} (hv : v ∈ extremalSpace s ω) (a b : ι) {c : ι} (j : Fin (N a b c)) :
    ((ω ^ s a b c j : Circle) : ℂ) • ((perronFrobeniusDim N c : ℂ)⁻¹ •
      phaseMatrix s ω c *ᵥ v) = ((perronFrobeniusDim N a : ℂ)⁻¹ • phaseMatrix s ω a) *ᵥ
        ((perronFrobeniusDim N b : ℂ)⁻¹ • phaseMatrix s ω b *ᵥ v) := by
  have hR := h.isRegularFamily_phaseMatrix hd ω
  have hd0 : ∀ a, (perronFrobeniusDim N a : ℂ) ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.2 (h.isFusionRing.perronFrobeniusDim_pos a).ne'
  set w := ((perronFrobeniusDim N a : ℂ)⁻¹ • phaseMatrix s ω a) *ᵥ
    ((perronFrobeniusDim N b : ℂ)⁻¹ • phaseMatrix s ω b *ᵥ v) with hw
  have hwv : ((perronFrobeniusDim N a : ℂ) * perronFrobeniusDim N b) • w =
      (phaseMatrix s ω a * phaseMatrix s ω b) *ᵥ v := by
    rw [hw, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul, smul_smul]
    have : (perronFrobeniusDim N a : ℂ) * perronFrobeniusDim N b *
        (perronFrobeniusDim N a : ℂ)⁻¹ * (perronFrobeniusDim N b : ℂ)⁻¹ = 1 := by
      field_simp [hd0 a, hd0 b]
    rw [this, one_smul]
  have hnorm : ‖WithLp.toLp 2 w‖ = ‖WithLp.toLp 2 v‖ := by
    have hpos := h.isFusionRing.perronFrobeniusDim_pos
    rw [hw, Matrix.smul_mulVec, WithLp.toLp_smul, norm_smul, h.norm_mulVec_of_mem_extremalSpace hd a
      (Submodule.smul_mem _ _ (h.mulVec_mem_extremalSpace hd b hv)), WithLp.toLp_smul, norm_smul,
      h.norm_mulVec_of_mem_extremalSpace hd b hv, norm_inv, norm_inv, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (hpos a).le, Real.norm_of_nonneg (hpos b).le]
    field_simp [(hpos a).ne', (hpos b).ne']
  have key := eq_smul_of_sum_eq_of_norm_le (v := WithLp.toLp 2 w)
    (x := fun j : Σ c, Fin (N a b c) => WithLp.toLp 2
      (((ω ^ s a b j.1 j.2 : Circle) : ℂ) • (phaseMatrix s ω j.1 *ᵥ v)))
    (t := fun j => perronFrobeniusDim N j.1) (fun j => ?_) ?_ ⟨c, j⟩
  · have h1 := congrArg WithLp.ofLp key
    change ((ω ^ s a b c j : Circle) : ℂ) • (phaseMatrix s ω c *ᵥ v) =
      (perronFrobeniusDim N c : ℂ) • w at h1
    rw [smul_comm, h1, smul_smul, inv_mul_cancel₀ (hd0 c), one_smul]
  · rw [WithLp.toLp_smul, norm_smul, Circle.norm_coe, one_mul, hnorm]
    exact h.norm_phaseMatrix_mulVec_le hd ω _ _
  · have hsum : ∑ j : Σ c, Fin (N a b c), perronFrobeniusDim N j.1 =
        perronFrobeniusDim N a * perronFrobeniusDim N b := by
      rw [h.isFusionRing.isFusionCharacter_perronFrobeniusDim.2 a b]
      simp [Fintype.sum_sigma]
    rw [hsum, Complex.ofReal_mul, ← WithLp.toLp_smul, hwv, ← WithLp.toLp_sum, hR.mul,
      Matrix.sum_mulVec, Fintype.sum_sigma]
    simp only [Matrix.smul_mulVec, ← Finset.sum_smul]
    rfl

/-- An index: a function on the labels with `ind a + ind b = s + ind c` for every channel `T^s O_c`
of every product `O_a O_b`. -/
def IsIndex (s : ∀ a b c, Fin (N a b c) → ℤ) (ind : ι → ℚ) : Prop :=
  ∀ a b c (j : Fin (N a b c)), ind a + ind b = s a b c j + ind c

/-- **The index of a noninvertible symmetry.** For a matrix product operator symmetry with fusion
up to translations there is exactly one function `ind : I → ℚ` on the labels with
`ind a + ind b = s + ind c` for every channel `T^s O_c` of every product `O_a O_b`. -/
theorem existsUnique_index (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d) :
    ∃! ind, IsIndex s ind := by
  have hF := h.isFusionRing
  obtain ⟨ω, hω⟩ := Circle.exists_forall_zpow_eq_one
  have hd0 : ∀ a, (perronFrobeniusDim N a : ℂ) ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.2 (hF.perronFrobeniusDim_pos a).ne'
  have hchan : ∀ a b, ∃ c, Nonempty (Fin (N a b c)) := fun a b => by
    have h1 := mul_pos (hF.perronFrobeniusDim_pos a) (hF.perronFrobeniusDim_pos b)
    rw [hF.isFusionCharacter_perronFrobeniusDim.2] at h1
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
    exact ⟨c, ⟨0, Nat.pos_of_ne_zero (by exact_mod_cast left_ne_zero_of_mul hc)⟩⟩
  -- the determinants of the isometries `Λ_a / d_a` on the extremal space
  let W := extremalSpace s ω
  let T : ι → W →ₗ[ℂ] W := fun a =>
    ((perronFrobeniusDim N a : ℂ)⁻¹ • (phaseMatrix s ω a).mulVecLin).restrict fun v hv =>
      Submodule.smul_mem _ _ (h.mulVec_mem_extremalSpace hd a hv)
  let z : Circle := ω ^ Module.finrank ℂ W
  have hz : ∀ k : ℤ, z ^ k = 1 → k = 0 := fun k hk => by
    have hn : Module.finrank ℂ W ≠ 0 := fun h0 =>
      h.extremalSpace_ne_bot hd ω (Submodule.finrank_eq_zero.1 h0)
    have h1 := hω (Module.finrank ℂ W * k) (by rw [zpow_mul, zpow_natCast]; exact hk)
    simpa [hn] using h1
  let δ : ι → ℂ := fun a => LinearMap.det (T a)
  have hδ : ∀ a b c (j : Fin (N a b c)), δ a * δ b = ((z ^ s a b c j : Circle) : ℂ) * δ c :=
    fun a b c j => by
      have h1 : T a * T b = ((ω ^ s a b c j : Circle) : ℂ) • T c := LinearMap.ext fun v =>
        Subtype.ext (by
          have := h.mul_mulVec_eq_of_channel hd v.property a b j
          rw [Matrix.smul_mulVec] at this
          exact this.symm)
      change LinearMap.det (T a) * LinearMap.det (T b) = _ * LinearMap.det (T c)
      rw [← map_mul, h1, LinearMap.det_smul, ← Circle.coe_pow]
      congr 2
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have hδe : δ e = 1 := by
    have h1 : T e = 1 := LinearMap.ext fun v => Subtype.ext (by
      simp [T, (h.isRegularFamily_phaseMatrix hd ω).unit, hF.perronFrobeniusDim_unit])
    change LinearMap.det (T e) = 1
    rw [h1, map_one]
  have hδ0 : ∀ a, δ a ≠ 0 := fun a => by
    have hj : 0 < N a (dual a) e := by simp [hF.apply_unit]
    have h1 := hδ a (dual a) e ⟨0, hj⟩
    rw [hδe, mul_one] at h1
    exact left_ne_zero_of_mul (h1 ▸ Circle.coe_ne_zero _)
  -- some power of each determinant is a power of `z`
  have hpow : ∀ a, ∃ m : ℕ, m ≠ 0 ∧ ∃ k : ℤ, δ a ^ m = ((z ^ k : Circle) : ℂ) := fun a => by
    have h1 : ∀ i : ℕ, ∃ c, ∃ k : ℤ, δ a ^ i = ((z ^ k : Circle) : ℂ) * δ c := fun i => by
      induction i with
      | zero => exact ⟨e, 0, by simp [hδe]⟩
      | succ i ih =>
        obtain ⟨c, k, hk⟩ := ih
        obtain ⟨c', ⟨j⟩⟩ := hchan c a
        exact ⟨c', k + s c a c' j, by
          rw [pow_succ, hk, mul_assoc, hδ c a c' j, zpow_add, Circle.coe_mul, mul_assoc]⟩
    choose c k hk using h1
    obtain ⟨i, i', hne, hc⟩ := Finite.exists_ne_map_eq_of_infinite c
    wlog hlt : i < i' generalizing i i'
    · exact this i' i hne.symm hc.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    refine ⟨i' - i, by lia, k i' - k i, ?_⟩
    have h2 := hk i'
    rw [← hc, ← Nat.sub_add_cancel hlt.le, pow_add, hk i, Nat.sub_add_cancel hlt.le] at h2
    have h3 : ((z ^ k i : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    refine mul_right_cancel₀ (mul_ne_zero h3 (hδ0 (c i))) (h2.trans ?_)
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, sub_add_cancel]
  choose m hm k hk using hpow
  refine existsUnique_of_exists_of_unique ⟨fun a => k a / m a, fun a b c j => ?_⟩
    fun x y hx hy => ?_
  · have h1 := congrArg (· ^ (m a * m b * m c)) (hδ a b c j)
    have ha : δ a ^ (m a * m b * m c) = ((z ^ (k a * (m b * m c)) : Circle) : ℂ) := by
      rw [mul_assoc, pow_mul, hk, ← Circle.coe_pow, zpow_mul, ← Nat.cast_mul, zpow_natCast]
    have hb : δ b ^ (m a * m b * m c) = ((z ^ (k b * (m a * m c)) : Circle) : ℂ) := by
      rw [mul_comm (m a), mul_assoc, pow_mul, hk, ← Circle.coe_pow, zpow_mul, ← Nat.cast_mul,
        zpow_natCast]
    have hc : δ c ^ (m a * m b * m c) = ((z ^ (k c * (m a * m b)) : Circle) : ℂ) := by
      rw [mul_comm _ (m c), pow_mul, hk, ← Circle.coe_pow, zpow_mul, ← Nat.cast_mul, zpow_natCast]
    have hs : ((z ^ s a b c j : Circle) : ℂ) ^ (m a * m b * m c) =
        ((z ^ (s a b c j * (m a * m b * m c)) : Circle) : ℂ) := by
      rw [← Circle.coe_pow, zpow_mul, ← Nat.cast_mul, ← Nat.cast_mul, zpow_natCast]
    simp only [mul_pow, ha, hb, hc, hs, ← Circle.coe_mul, ← zpow_add] at h1
    have h2 := hz _ ((zpow_sub z _ _).trans (mul_inv_eq_one.2 (Circle.ext h1)))
    have h3 : (k a * (m b * m c) + k b * (m a * m c) : ℚ) =
        s a b c j * (m a * m b * m c) + k c * (m a * m b) := by exact_mod_cast sub_eq_zero.1 h2
    have := hm a
    have := hm b
    have := hm c
    field_simp
    linear_combination h3
  · -- the difference of two indices is additive on channels and has a maximum and a minimum
    have hle : ∀ f : ι → ℚ, (∀ a b c, Nonempty (Fin (N a b c)) → f a + f b = f c) →
        ∀ a, f a ≤ 0 := fun f hf a => by
      obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ f ⟨a, Finset.mem_univ a⟩
      obtain ⟨c, hc⟩ := hchan b b
      linarith [hf b b c hc, hb c (Finset.mem_univ c), hb a (Finset.mem_univ a)]
    funext a
    have h1 := hle (x - y) (fun a b c ⟨j⟩ => by
      simp only [Pi.sub_apply]; linarith [hx a b c j, hy a b c j]) a
    have h2 := hle (y - x) (fun a b c ⟨j⟩ => by
      simp only [Pi.sub_apply]; linarith [hx a b c j, hy a b c j]) a
    simp only [Pi.sub_apply] at h1 h2
    linarith

/-- **One translation for each channel.** A label occurs in a product with a single
translation. -/
theorem shift_eq (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d) {a b c : ι}
    (j j' : Fin (N a b c)) : s a b c j = s a b c j' := by
  obtain ⟨ind, hind, -⟩ := h.existsUnique_index hd
  have h1 := (hind a b c j).symm.trans (hind a b c j')
  exact_mod_cast add_right_cancel h1

/-- The identity has index zero. -/
theorem IsIndex.unit (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    {ind : ι → ℚ} (hind : IsIndex s ind) : ind e = 0 := by
  have hj : 0 < N e e e := by simp [h.isFusionRing.unit_left]
  have hs : ∀ L, 0 < L → translation d L (s e e e ⟨0, hj⟩) = (1 : ℂ) ^ L • 1 := fun L hL => by
    have h1 := h.mpo_mul_mpo e e L hL
    rw [Finset.sum_eq_single e (fun c _ hc => ?_) (by simp)] at h1
    · have hN : N e e e = 1 := by simp [h.isFusionRing.unit_left]
      have : Subsingleton (Fin (N e e e)) := by rw [hN]; infer_instance
      rw [Fintype.sum_subsingleton _ ⟨0, hj⟩, h.mpo_unit L hL, Matrix.mul_one, Matrix.mul_one] at h1
      rw [← h1, one_pow, one_smul]
    · have hN : N e e c = 0 := by simpa [hc] using (h.isFusionRing.isFusionUnit e c).1
      have : IsEmpty (Fin (N e e c)) := by rw [hN]; infer_instance
      exact Fintype.sum_empty _
  have h1 := hind e e e ⟨0, hj⟩
  rw [eq_zero_of_forall_translation_eq_smul_one hd hs] at h1
  simpa using h1

/-- If `O_a† = T^r O_{a*}`, then the indices of `a` and `a*` add up to `-r`. -/
theorem IsIndex.add_dual (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    {ind : ι → ℚ} (hind : IsIndex s ind) (a : ι) : ind a + ind (dual a) = -r a := by
  have hF := h.isFusionRing
  obtain ⟨ω, hω⟩ := Circle.exists_forall_zpow_eq_one
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h.extremalSpace_ne_bot hd ω)
  have hR := h.isRegularFamily_phaseMatrix hd ω
  have hd0 : ∀ a, (perronFrobeniusDim N a : ℂ) ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.2 (hF.perronFrobeniusDim_pos a).ne'
  have hvv : star v ⬝ᵥ v ≠ 0 := fun h0 => hv0 (dotProduct_star_self_eq_zero.1 h0)
  -- the channel `T^s` of `O_{a*} O_a` acts on the extremal space as `T^{-r}`
  have key : ∀ (b : ι) (j : Fin (N (dual b) b e)), r b + s (dual b) b e j = 0 := fun b j => by
    have h1 := h.mul_mulVec_eq_of_channel hd hv (dual b) b j
    rw [hR.unit, hF.perronFrobeniusDim_unit, hF.perronFrobeniusDim_dual, Matrix.one_mulVec,
      Complex.ofReal_one, inv_one, one_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec] at h1
    have h2 : (phaseMatrix s ω b)ᴴ *ᵥ (phaseMatrix s ω b *ᵥ v) =
        (((ω ^ (r b + s (dual b) b e j) : Circle) : ℂ) * (perronFrobeniusDim N b : ℂ) ^ 2) • v := by
      rw [Matrix.mulVec_mulVec, hR.conjTranspose, Matrix.smul_mul, Matrix.smul_mulVec, zpow_add,
        Circle.coe_mul, mul_right_comm, mul_smul, h1, smul_smul, smul_smul]
      congr 1
      field_simp [hd0 b]
    have h3 : star (phaseMatrix s ω b *ᵥ v) ⬝ᵥ (phaseMatrix s ω b *ᵥ v) =
        (perronFrobeniusDim N b : ℂ) ^ 2 * (star v ⬝ᵥ v) := by
      have := congrArg (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) (h.norm_mulVec_of_mem_extremalSpace hd b hv)
      rw [dotProduct_comm, dotProduct_comm (star v), ← EuclideanSpace.inner_toLp_toLp,
        ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      simpa [mul_pow] using this
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, h2, dotProduct_smul, smul_eq_mul] at h3
    have h4 := mul_right_cancel₀ hvv h3
    exact hω _ (Circle.ext (by simpa [hd0 b] using h4))
  have hj : 0 < N (dual a) a e := by simp [hF.apply_unit, hF.dual_dual]
  have h1 := hind _ _ _ ⟨0, hj⟩
  have h2 : (r a + s (dual a) a e ⟨0, hj⟩ : ℚ) = 0 := by exact_mod_cast key a ⟨0, hj⟩
  have h3 := hind.unit h hd
  linarith

end IsMPOFusionUpToTranslation

end MPOTensor
