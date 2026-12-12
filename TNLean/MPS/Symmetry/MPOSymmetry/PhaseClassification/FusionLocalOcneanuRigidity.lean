/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwisePhaseClassification
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.SingleBlockCoupledPentagon

/-!
# Local Ocneanu rigidity and varying-bond phase invariance for `m ≤ 1` fusion actions

Establishes unconditional local Ocneanu rigidity (`LocallyRigidSingleBlockLSymbols`) and
varying-bond pointwise-normal exact-MPS phase invariance for every finite fusion-category action
with single-block multiplicities `∀ a, m a ≤ 1` whose positive fusion multiplicities are
left-cancellative on the support `H = {a | m a = 1}` — covering in particular all group fusion
rings with arbitrary (possibly anomalous/twisted) `3`-cocycles `Vec_G^ω`, and every fusion
character (`m ≤ 1`) of a fusion ring with Frobenius reciprocity:

1. `IsLeftCancellativeOnSupport` characterizes the minimal cancellativity condition on `H`;
   `isLeftCancellativeOnSupport_of_frobenius` and `isLeftCancellativeOnSupport_of_groupFusion`
   discharge it automatically from Frobenius reciprocity or group fusion tables.
2. `locallyRigidSingleBlockLSymbols_of_le_one` and
   `locallyRigidSingleBlockLSymbols_of_groupFusion` prove that `SingleBlockCoupledPentagonLocus F`
   satisfies `LocallyRigidSingleBlockLSymbols` for arbitrary `F : FusionFSymbols Nf` via
   `Complex.log` on the open half-plane neighborhood `Re(L'/L) > 0` and finite group averaging.
3. `actionLMatrixGaugeEquiv_endpoints_of_le_one`,
   `actionLMatrixGaugeEquiv_endpoints_of_le_one_of_isNormal`, and
   `actionLMatrixGaugeEquiv_endpoints_of_groupFusion` discharge `hRigid` in
   `FusionPointwiseNormalMPSGroundPath.actionLMatrixGaugeEquiv_embedded_endpoints_of_locallyRigid`,
   yielding unconditional varying-bond `ActionLMatrixGaugeEquiv` invariance.
4. `IsSameFusionMPOPointwiseExactMPSPhaseWithF` packages `IsSameFusionMPOPointwiseExactMPSPhase`
   with fixed ambient fusion `F`-symbols (`SatisfiesFusionSynthesisFMove WF F`), yielding
   unconditional necessity (`actionLMatrixGaugeEquiv_of_le_one`) and a bidirectional (`↔`)
   classification theorem for `m = 1` scalar-Gram endpoints
   (`isSameFusionMPOPointwiseExactMPSPhaseWithF_iff_actionLMatrixGaugeEquiv_of_scalarGram`).

**Scope restriction (multiplicity `m ≤ 1` and interior exact MPS ground lines):** Local Ocneanu
rigidity in this module covers single-block actions with `∀ a, m a ≤ 1` and left-cancellative
support; general higher-multiplicity fusion categories and beyond-MPS gapped paths remain open
(for multiplicity-2 `Rep(S₃)`, see `RepS3LocalOcneanuRigidity`). See
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 and 5 (`coupledpent`,
`defphase`, lines 554–605, 1240–1692); Etingof–Nikshych–Ostrik 2005, Thm. 2.28.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open TNLean.MPS.MPOPointwiseGroundPathClass (IsUniqueGroundLine)
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace MPSTensor.MPOSymmetry

/-! ### Left-cancellative unit-multiplicity support -/

section SupportCancellativity

/-- Left-cancellativity of positive fusion multiplicities on the unit-multiplicity support
`{a | m a = 1}`: for `a, b₁, b₂, c` of multiplicity `1`, if `c` appears in both `a × b₁` and
`a × b₂` then `b₁ = b₂`. -/
def IsLeftCancellativeOnSupport {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ)
    (m : Fin r → ℕ) : Prop :=
  ∀ a b₁ b₂ c : Fin r,
    m a = 1 → m b₁ = 1 → m b₂ = 1 → m c = 1 →
    0 < Nf a b₁ c → 0 < Nf a b₂ c → b₁ = b₂

/-- Every fusion character (`m ≤ 1`) of a fusion ring with Frobenius reciprocity
`Nf a b c = Nf (dual a) c b` and duality-invariant multiplicities `m (dual a) = m a` satisfies
`IsLeftCancellativeOnSupport Nf m`. -/
theorem isLeftCancellativeOnSupport_of_frobenius {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (dual : Fin r → Fin r)
    (hfrob : ∀ a b c : Fin r, Nf a b c = Nf (dual a) c b)
    (hdual_m : ∀ a : Fin r, m (dual a) = m a)
    (hchar : ∀ a b : Fin r, (∑ c : Fin r, Nf a b c * m c) = m a * m b) :
    IsLeftCancellativeOnSupport Nf m := by
  intro a b₁ b₂ c ha hb₁ hb₂ hc h₁ h₂
  by_contra hne
  have hsum : (∑ b : Fin r, Nf (dual a) c b * m b) = 1 := by
    rw [hchar (dual a) c, hdual_m a, ha, hc, mul_one]
  have hge : Nf (dual a) c b₁ * m b₁ + Nf (dual a) c b₂ * m b₂ ≤
      ∑ b : Fin r, Nf (dual a) c b * m b := by
    have hsub : ({b₁, b₂} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun b ↦ Nf (dual a) c b * m b) hsub
    rwa [Finset.sum_pair hne] at hle
  rw [← hfrob a b₁ c, ← hfrob a b₂ c, hb₁, hb₂, mul_one, mul_one, hsum] at hge
  omega

/-- Every finite group fusion table `Nf a b c = if c = eG (eG.symm a * eG.symm b) then 1 else 0`
is automatically left-cancellative on support for any multiplicity vector `m`. -/
theorem isLeftCancellativeOnSupport_of_groupFusion {r : ℕ} {G : Type*} [Group G]
    (eG : G ≃ Fin r) (Nf : Fin r → Fin r → Fin r → ℕ)
    (hNf : ∀ a b c, Nf a b c = if c = eG (eG.symm a * eG.symm b) then 1 else 0)
    (m : Fin r → ℕ) :
    IsLeftCancellativeOnSupport Nf m := by
  intro a b₁ b₂ c _ _ _ _ h₁ h₂
  rw [hNf] at h₁ h₂
  have hc₁ : c = eG (eG.symm a * eG.symm b₁) := by by_contra h; simp [h] at h₁
  have hc₂ : c = eG (eG.symm a * eG.symm b₂) := by by_contra h; simp [h] at h₂
  have hmul : eG.symm a * eG.symm b₁ = eG.symm a * eG.symm b₂ :=
    eG.injective (hc₁.symm.trans hc₂)
  exact eG.symm.injective (mul_left_cancel hmul)

end SupportCancellativity

/-! ### Local Ocneanu rigidity for `m ≤ 1` coupled-pentagon loci -/

section LocalRigidityLeOne

private theorem card_fusionAction_eq_mul_of_invertible {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {L : SingleBlockLSymbols Nf m} (hInv : IsInvertibleSingleBlockLSymbol L) (a b : Fin r) :
    (∑ c : Fin r, m c * Nf a b c) = m a * m b := by
  obtain ⟨M, hLM, hML⟩ := hInv a b
  let e : (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0 → ℂ) ≃ₗ[ℂ]
      (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0 → ℂ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (L a b)) (Matrix.toLin' M)
      (by rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, hLM,
        Matrix.mulVecLin_one])
      (by rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, hML,
        Matrix.mulVecLin_one])
  have hcard :
      Fintype.card (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) =
        Fintype.card (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using e.finrank_eq
  simpa only [FusionActionMultiplicity, SequentialActionMultiplicity, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    one_mul] using hcard

private theorem exists_unique_one_of_sum_eq_one {r : ℕ} (f : Fin r → ℕ)
    (hsum : (∑ c : Fin r, f c) = 1) :
    ∃ c : Fin r, f c = 1 ∧ ∀ c' : Fin r, c' ≠ c → f c' = 0 := by
  obtain ⟨c, _, hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hle : f c ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
  have hc1 : f c = 1 := by omega
  refine ⟨c, hc1, fun c' hne ↦ ?_⟩
  have hpair : f c + f c' ≤ ∑ x : Fin r, f x := by
    have h := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ ({c, c'} : Finset (Fin r)))
    rwa [Finset.sum_pair hne.symm] at h
  omega

private def scalarGL {n : ℕ} (w : ℂ) (hw : w ≠ 0) : GL (Fin n) ℂ :=
  ⟨w • 1, w⁻¹ • 1, by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hw, one_smul],
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hw, one_smul]⟩

private lemma scalarGL_apply {n : ℕ} (hn : n = 1) (w : ℂ) (hw : w ≠ 0) (i j : Fin n) :
    ((scalarGL (n := n) w hw : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j = w := by
  have hij : i = j := by ext; omega
  subst hij
  simp [scalarGL]

private lemma scalarGL_inv_apply {n : ℕ} (hn : n = 1) (w : ℂ) (hw : w ≠ 0) (i j : Fin n) :
    (((scalarGL (n := n) w hw)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
      w⁻¹ := by
  have hij : i = j := by ext; omega
  subst hij; change (w⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) i i = w⁻¹; simp

/-- For an invertible single-block `L`-symbol, two labels of multiplicity one fuse through exactly
one channel, which again has multiplicity one. -/
private theorem exists_supportMul_of_invertible {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {L : SingleBlockLSymbols Nf m} (hInv : IsInvertibleSingleBlockLSymbol L) :
    ∃ mul : {x : Fin r // m x = 1} → {x : Fin r // m x = 1} → {x : Fin r // m x = 1},
      (∀ a b, Nf a.val b.val (mul a b).val = 1) ∧
        ∀ a b (c : Fin r), c ≠ (mul a b).val → m c * Nf a.val b.val c = 0 := by
  have huniq : ∀ a b : {x : Fin r // m x = 1}, ∃ c : Fin r, m c * Nf a.val b.val c = 1 ∧
      ∀ c' : Fin r, c' ≠ c → m c' * Nf a.val b.val c' = 0 := fun a b ↦
    exists_unique_one_of_sum_eq_one (fun c ↦ m c * Nf a.val b.val c)
      (by rw [card_fusionAction_eq_mul_of_invertible hInv, a.property, b.property, mul_one])
  choose c hc hzero using huniq
  exact ⟨fun a b ↦ ⟨c a b, (mul_eq_one.mp (hc a b)).1⟩, fun a b ↦ (mul_eq_one.mp (hc a b)).2,
    hzero⟩

/-- When exactly one fusion channel has nonzero weight and it has multiplicity one, every
fusion-action multiplicity label is the unique label of that channel. -/
private theorem fusionActionMultiplicity_eq_of_unique {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} {a b c₀ : Fin r} (hc₀ : m c₀ = 1)
    (hN : Nf a b c₀ = 1) (hzero : ∀ c, c ≠ c₀ → m c * Nf a b c = 0)
    (q : FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) :
    q = ⟨c₀, ⟨0, show 0 < m c₀ by omega⟩, ⟨0, by omega⟩⟩ := by
  obtain ⟨c, ⟨k, hk⟩, ⟨μ, hμ⟩⟩ := q
  change k < m c at hk
  have hc : c = c₀ := by
    by_contra hne
    exact mul_ne_zero (by omega : m c ≠ 0) (by omega : Nf a b c ≠ 0) (hzero c hne)
  subst hc
  obtain rfl : k = 0 := by omega
  obtain rfl : μ = 0 := by omega
  rfl

/-- A triple sum over channels, multiplicity labels and fusion labels collapses to the unique
channel of nonzero weight, when that channel has multiplicity one. -/
private theorem sum_fusionLabels_eq_single {r : ℕ} {m N : Fin r → ℕ} (c₀ : Fin r)
    (hm : m c₀ = 1) (hN : N c₀ = 1) (hzero : ∀ v, v ≠ c₀ → m v * N v = 0)
    (f : (v : Fin r) → Fin (m v) → Fin (N v) → ℂ) :
    ∑ v, ∑ n, ∑ η, f v n η = f c₀ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have hrest : ∀ v, v ≠ c₀ → ∑ n, ∑ η, f v n η = 0 := fun v hv ↦
    Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun η _ ↦ by
      have h0 := hzero v hv
      have := n.isLt; have := η.isLt
      rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
  rw [Fintype.sum_eq_single c₀ hrest,
    Fintype.sum_eq_single ⟨0, by omega⟩ fun n hn ↦ (hn (by ext; have := n.isLt; omega)).elim,
    Fintype.sum_eq_single ⟨0, by omega⟩ fun η hη ↦ (hη (by ext; have := η.isLt; omega)).elim]

/-- Left multiplication by a label of multiplicity one is bijective on such labels, by left
cancellativity of the fusion multiplicities. -/
private theorem bijective_supportMul {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (hCanc : IsLeftCancellativeOnSupport Nf m)
    (mul : {x : Fin r // m x = 1} → {x : Fin r // m x = 1} → {x : Fin r // m x = 1})
    (hNf_mul : ∀ a b, Nf a.val b.val (mul a b).val = 1) (b : {x : Fin r // m x = 1}) :
    Function.Bijective (fun c ↦ mul b c) :=
  Finite.injective_iff_bijective.mp fun c₁ c₂ heq ↦ by
    have h1 : 0 < Nf b.val c₁.val (mul b c₁).val := by rw [hNf_mul b c₁]; exact Nat.one_pos
    have h2 : 0 < Nf b.val c₂.val (mul b c₁).val := by
      rw [heq, hNf_mul b c₂]; exact Nat.one_pos
    exact Subtype.ext (hCanc b.val c₁.val c₂.val (mul b c₁).val b.property c₁.property
      c₂.property (mul b c₁).property h1 h2)

/-- Ratios of two nonvanishing solutions of the same scalar pentagon relation satisfy the
two-cocycle relation. -/
private theorem div_mul_div_eq_of_pentagon {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ f : ℂ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hx₄ : x₄ ≠ 0) (hf : f ≠ 0)
    (hx : x₁ * x₂ * f = x₃ * x₄) (hy : y₁ * y₂ * f = y₃ * y₄) :
    y₁ / x₁ * (y₂ / x₂) = y₃ / x₃ * (y₄ / x₄) := by
  rw [div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hx₁ hx₂) (mul_ne_zero hx₃ hx₄)]
  apply mul_right_cancel₀ hf
  linear_combination (x₃ * x₄) * hy - (y₃ * y₄) * hx

/-- A two-cocycle with values in the open right half-plane, on a finite set whose left
multiplications are bijective, is the exponential of a coboundary. -/
private theorem exists_exp_coboundary_of_re_pos {H : Type*} [Finite H] [Nonempty H]
    (mul : H → H → H) (hmul_bij : ∀ b, Function.Bijective (fun c ↦ mul b c)) (u : H → H → ℂ)
    (hu_re : ∀ a b, 0 < (u a b).re)
    (hcocyc : ∀ a b c, u a b * u (mul a b) c = u b c * u a (mul b c)) :
    ∃ g : H → ℂ, ∀ a b,
      Complex.exp (g a) * Complex.exp (g b) * (Complex.exp (g (mul a b)))⁻¹ = u a b := by
  have := Fintype.ofFinite H
  have hu_ne : ∀ a b : H, u a b ≠ 0 := fun a b hz ↦ by
    have hpos := hu_re a b; rw [hz] at hpos; simp at hpos
  let z : H → H → ℂ := fun a b ↦ Complex.log (u a b)
  have hz_im : ∀ a b : H, |(z a b).im| < Real.pi / 2 := fun a b ↦ by
    rw [Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hu_re a b))
  have hz_cocyc : ∀ a b c : H, z a b + z (mul a b) c = z b c + z a (mul b c) := fun a b c ↦ by
    let Δ : ℂ := z a b + z (mul a b) c - z b c - z a (mul b c)
    have hΔ_exp : Complex.exp Δ = 1 := by
      dsimp only [Δ, z]
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_log (hu_ne _ _),
        Complex.exp_log (hu_ne _ _), Complex.exp_log (hu_ne _ _), Complex.exp_log (hu_ne _ _),
        div_div, hcocyc a b c, div_self (mul_ne_zero (hu_ne _ _) (hu_ne _ _))]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hΔ_exp
    have him : Δ.im = (k : ℝ) * (2 * Real.pi) := by rw [hk]; simp
    have hlt : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← him]
      have h1 : Δ.im = (z a b).im + (z (mul a b) c).im - (z b c).im - (z a (mul b c)).im := by
        simp [Δ]
      rw [h1]
      have htri1 := abs_sub ((z a b).im + (z (mul a b) c).im - (z b c).im) (z a (mul b c)).im
      have htri2 := abs_sub ((z a b).im + (z (mul a b) c).im) (z b c).im
      have htri3 := abs_add_le (z a b).im (z (mul a b) c).im
      linarith [hz_im a b, hz_im (mul a b) c, hz_im b c, hz_im a (mul b c)]
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [abs_mul, abs_of_pos hpi] at hlt
    have hk_lt : |(k : ℝ)| < 1 := by nlinarith
    have hk_int : |k| < 1 := by exact_mod_cast hk_lt
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp hk_int
    rw [hk0] at hk; simp only [Int.cast_zero, zero_mul] at hk
    exact sub_eq_zero.mp (by linear_combination hk)
  let N : ℂ := (Fintype.card H : ℂ)
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let g : H → ℂ := fun a ↦ N⁻¹ * ∑ c : H, z a c
  have hg_cob : ∀ a b : H, g a + g b - g (mul a b) = z a b := fun a b ↦ by
    have hsum : ∑ c : H, (z a b + z (mul a b) c) = ∑ c : H, (z b c + z a (mul b c)) :=
      Finset.sum_congr rfl fun c _ ↦ hz_cocyc a b c
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    have hshift : (∑ c : H, z a (mul b c)) = ∑ c : H, z a c :=
      Fintype.sum_equiv (Equiv.ofBijective _ (hmul_bij b)) _ _ fun _ ↦ rfl
    rw [hshift] at hsum
    have hNg : ∀ x : H, N * g x = ∑ c : H, z x c := fun x ↦ by
      dsimp only [g]; rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
    apply mul_left_cancel₀ hN_ne
    calc N * (g a + g b - g (mul a b))
        = N * g a + N * g b - N * g (mul a b) := by ring
      _ = (∑ c : H, z a c) + (∑ c : H, z b c) - ∑ c : H, z (mul a b) c := by
          rw [hNg a, hNg b, hNg (mul a b)]
      _ = N * z a b := by linear_combination -hsum
  refine ⟨g, fun a b ↦ ?_⟩
  rw [← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_add, ← sub_eq_add_neg, hg_cob a b,
    Complex.exp_log (hu_ne a b)]

/-- **Local Ocneanu rigidity for all `m ≤ 1` left-cancellative fusion actions:** for any finite
fusion multiplicities `Nf`, any `m : Fin r → ℕ` with `∀ a, m a ≤ 1` and
`IsLeftCancellativeOnSupport Nf m`, and ANY fusion `F`-symbols `F : FusionFSymbols Nf` (including
nontrivial / anomalous `3`-cocycles), the coupled-pentagon locus
`SingleBlockCoupledPentagonLocus (m := m) F` satisfies `LocallyRigidSingleBlockLSymbols`.
Source: GLM23, `arXiv:2203.12563v3`, §5; Etingof–Nikshych–Ostrik 2005, Thm. 2.28. -/
theorem locallyRigidSingleBlockLSymbols_of_le_one {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (hm : ∀ a, m a ≤ 1) (hCanc : IsLeftCancellativeOnSupport Nf m)
    (F : FusionFSymbols Nf) :
    LocallyRigidSingleBlockLSymbols (SingleBlockCoupledPentagonLocus (m := m) F) := by
  classical
  refine ⟨coupledPentagon_regauge_invariant F, fun L hL ↦ ?_⟩
  let H := { x : Fin r // m x = 1 }
  obtain ⟨mul, hNf_mul, hzero_mul⟩ := exists_supportMul_of_invertible hL.1
  let i₀ : ∀ x : H, Fin (m x.val) := fun x ↦ ⟨0, by rw [x.property]; exact Nat.one_pos⟩
  let μ₀ : ∀ a b : H, Fin (Nf a.val b.val (mul a b).val) :=
    fun a b ↦ ⟨0, by rw [hNf_mul a b]; exact Nat.one_pos⟩
  let pH : ∀ a b : H,
      SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a.val b.val 0 0 :=
    fun a b ↦ ⟨0, i₀ a, i₀ b⟩
  let qH : ∀ a b : H,
      FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a.val b.val 0 0 :=
    fun a b ↦ ⟨(mul a b).val, i₀ (mul a b), μ₀ a b⟩
  let Lval : SingleBlockLSymbols Nf m → H → H → ℂ :=
    fun L₁ a b ↦ L₁ a.val b.val (pH a b) (qH a b)
  have hq_uniq : ∀ (a b : H)
      (q : FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a.val b.val 0 0),
      q = qH a b := fun a b q ↦
    fusionActionMultiplicity_eq_of_unique (mul a b).property (hNf_mul a b) (hzero_mul a b) q
  have hLval_ne : ∀ (L₁ : SingleBlockLSymbols Nf m), IsInvertibleSingleBlockLSymbol L₁ →
      ∀ a b : H, Lval L₁ a b ≠ 0 := fun L₁ hInv₁ a b ↦ by
    obtain ⟨M, hLM, _⟩ := hInv₁ a.val b.val
    have h1 := congrFun (congrFun hLM (pH a b)) (pH a b)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single (qH a b)] at h1
    · exact left_ne_zero_of_mul_eq_one h1
    · intro q _ hq; exact (hq (hq_uniq a b q)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hPent_raw : ∀ (L₁ : SingleBlockLSymbols Nf m), SingleBlockCoupledPentagon F L₁ →
      ∀ a b c : H,
        (∑ χ' : Fin (Nf (mul a b).val c.val (mul a (mul b c)).val),
          Lval L₁ a b *
            L₁ (mul a b).val c.val (pH (mul a b) c)
              ⟨(mul a (mul b c)).val, i₀ (mul a (mul b c)), χ'⟩ *
            F a.val b.val c.val (mul a (mul b c)).val ⟨(mul a b).val, μ₀ a b, χ'⟩
              ⟨(mul b c).val, μ₀ b c, μ₀ a (mul b c)⟩) =
        Lval L₁ b c * Lval L₁ a (mul b c) := fun L₁ hPent₁ a b c ↦ by
    have hP := hPent₁ a.val b.val c.val (mul a (mul b c)).val (mul b c).val
      (i₀ a) (i₀ b) (i₀ c) (i₀ (mul a (mul b c))) (μ₀ b c) (μ₀ a (mul b c))
    have hLHS := sum_fusionLabels_eq_single (mul a b).val (mul a b).property (hNf_mul a b)
      (hzero_mul a b) fun v n η ↦
        ∑ χ' : Fin (Nf v c.val (mul a (mul b c)).val),
          L₁ a.val b.val ⟨0, i₀ a, i₀ b⟩ ⟨v, n, η⟩ *
            L₁ v c.val ⟨0, n, i₀ c⟩ ⟨(mul a (mul b c)).val, i₀ (mul a (mul b c)), χ'⟩ *
            F a.val b.val c.val (mul a (mul b c)).val ⟨v, η, χ'⟩
              ⟨(mul b c).val, μ₀ b c, μ₀ a (mul b c)⟩
    have hRHS :
        (∑ l : Fin (m (mul b c).val),
          L₁ b.val c.val ⟨0, i₀ b, i₀ c⟩ ⟨(mul b c).val, l, μ₀ b c⟩ *
            L₁ a.val (mul b c).val ⟨0, i₀ a, l⟩
              ⟨(mul a (mul b c)).val, i₀ (mul a (mul b c)), μ₀ a (mul b c)⟩) =
        Lval L₁ b c * Lval L₁ a (mul b c) := by
      rw [Finset.sum_eq_single (i₀ (mul b c))]
      · intro l _ hl
        exact (hl (by ext; have := l.isLt; have := (mul b c).property; omega)).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    exact hLHS.symm.trans (hP.trans hRHS)
  have hmul_assoc : ∀ a b c : H, mul (mul a b) c = mul a (mul b c) := fun a b c ↦ by
    by_contra hne
    have hval_ne : (mul a (mul b c)).val ≠ (mul (mul a b) c).val :=
      fun h ↦ hne (Subtype.ext h.symm)
    have hNf0 : Nf (mul a b).val c.val (mul a (mul b c)).val = 0 := by
      have h0 := hzero_mul (mul a b) c (mul a (mul b c)).val hval_ne
      rw [(mul a (mul b c)).property, one_mul] at h0; exact h0
    have hP := hPent_raw L hL.2 a b c
    have hLHS0 : (∑ χ' : Fin (Nf (mul a b).val c.val (mul a (mul b c)).val),
        Lval L a b *
          L (mul a b).val c.val (pH (mul a b) c)
            ⟨(mul a (mul b c)).val, i₀ (mul a (mul b c)), χ'⟩ *
          F a.val b.val c.val (mul a (mul b c)).val ⟨(mul a b).val, μ₀ a b, χ'⟩
            ⟨(mul b c).val, μ₀ b c, μ₀ a (mul b c)⟩) = 0 :=
      Finset.sum_eq_zero fun χ' _ ↦ by have := χ'.isLt; omega
    rw [hLHS0] at hP
    exact mul_ne_zero (hLval_ne L hL.1 b c) (hLval_ne L hL.1 a (mul b c)) hP.symm
  let χ₀ : ∀ a b c : H, Fin (Nf (mul a b).val c.val (mul a (mul b c)).val) := fun a b c ↦
    ⟨0, by
      rw [← congrArg Subtype.val (hmul_assoc a b c), hNf_mul (mul a b) c]; exact Nat.one_pos⟩
  let Fval : H → H → H → ℂ := fun a b c ↦
    F a.val b.val c.val (mul a (mul b c)).val ⟨(mul a b).val, μ₀ a b, χ₀ a b c⟩
      ⟨(mul b c).val, μ₀ b c, μ₀ a (mul b c)⟩
  have hPent_scalar : ∀ (L₁ : SingleBlockLSymbols Nf m), SingleBlockCoupledPentagon F L₁ →
      ∀ a b c : H,
        Lval L₁ a b * Lval L₁ (mul a b) c * Fval a b c =
          Lval L₁ b c * Lval L₁ a (mul b c) := fun L₁ hPent₁ a b c ↦ by
    have hP := hPent_raw L₁ hPent₁ a b c
    rw [Finset.sum_eq_single (χ₀ a b c)] at hP
    · have hcast :
          L₁ (mul a b).val c.val (pH (mul a b) c)
              ⟨(mul a (mul b c)).val, i₀ (mul a (mul b c)), χ₀ a b c⟩ =
            Lval L₁ (mul a b) c := by
        have hq :
            (⟨(mul a (mul b c)).val, i₀ (mul a (mul b c)), χ₀ a b c⟩ :
              FusionActionMultiplicity Nf (fun d (_ _ : Fin 1) ↦ m d) (mul a b).val c.val 0 0) =
            qH (mul a b) c := hq_uniq (mul a b) c _
        rw [hq]
      simpa only [hcast, Fval] using hP
    · intro χ' _ hχ'
      have h1 : Nf (mul a b).val c.val (mul a (mul b c)).val = 1 := by
        rw [← congrArg Subtype.val (hmul_assoc a b c)]; exact hNf_mul (mul a b) c
      exact (hχ' (by ext; have := χ'.isLt; omega)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hFval_ne : ∀ a b c : H, Fval a b c ≠ 0 := fun a b c h0 ↦ by
    have hP := hPent_scalar L hL.2 a b c
    rw [h0, mul_zero] at hP
    exact mul_ne_zero (hLval_ne L hL.1 b c) (hLval_ne L hL.1 a (mul b c)) hP.symm
  let U : Set (SingleBlockLSymbols Nf m) :=
    { L' | ∀ a b : H, 0 < (Lval L' a b / Lval L a b).re }
  have hUopen : IsOpen U := by
    have hEq : U = ⋂ a : H, ⋂ b : H,
        (fun L' : SingleBlockLSymbols Nf m ↦ (Lval L' a b / Lval L a b).re) ⁻¹' Set.Ioi 0 := by
      ext L'; simp [U]
    rw [hEq]
    refine isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦ ?_
    have hcont : Continuous (fun L' : SingleBlockLSymbols Nf m ↦ Lval L' a b) :=
      ((continuous_apply (qH a b)).comp ((continuous_apply (pH a b)).comp
        ((continuous_apply b.val).comp (continuous_apply a.val))))
    exact isOpen_Ioi.preimage (Complex.continuous_re.comp (hcont.div_const (Lval L a b)))
  have hLU : L ∈ U := fun a b ↦ by
    rw [div_self (hLval_ne L hL.1 a b)]; simp
  refine ⟨U, hUopen, hLU, fun L' ⟨hL', hL'U⟩ ↦ ?_⟩
  by_cases hH : IsEmpty H
  · refine ⟨fun _ ↦ 1, funext fun a ↦ funext fun b ↦ ?_⟩
    ext ⟨z, i, j⟩ q
    have hilt : i.val < m a := i.isLt
    have hma : m a = 1 := by have := hm a; omega
    exact (hH.false ⟨a, hma⟩).elim
  · have hHne : Nonempty H := not_isEmpty_iff.mp hH
    obtain ⟨g, hg⟩ := exists_exp_coboundary_of_re_pos mul (bijective_supportMul hCanc mul hNf_mul)
      (fun a b ↦ Lval L' a b / Lval L a b) (fun a b ↦ hL'U a b) fun a b c ↦
        div_mul_div_eq_of_pentagon (hLval_ne L hL.1 a b) (hLval_ne L hL.1 (mul a b) c)
          (hLval_ne L hL.1 b c) (hLval_ne L hL.1 a (mul b c)) (hFval_ne a b c)
          (hPent_scalar L hL.2 a b c) (hPent_scalar L' hL'.2 a b c)
    let G : ∀ a : Fin r, GL (Fin (m a)) ℂ := fun a ↦
      if ha : m a = 1 then scalarGL (Complex.exp (g ⟨a, ha⟩)) (Complex.exp_ne_zero _) else 1
    refine ⟨G, funext fun a ↦ funext fun b ↦ ?_⟩
    ext ⟨z₀, i, j⟩ q
    obtain rfl : z₀ = 0 := Fin.eq_zero z₀
    have hilt : i.val < m a := i.isLt
    have hjlt : j.val < m b := j.isLt
    have ha : m a = 1 := by have := hm a; omega
    have hb : m b = 1 := by have := hm b; omega
    let aH : H := ⟨a, ha⟩
    let bH : H := ⟨b, hb⟩
    have hi : i = i₀ aH := by ext; change i.val = 0; omega
    have hj : j = i₀ bH := by ext; change j.val = 0; omega
    have hq : q = qH aH bH := hq_uniq aH bH q
    subst hi; subst hj; rw [hq]
    simp only [regaugeSingleBlockLSymbols, qH]
    rw [Finset.sum_eq_single (i₀ aH), Finset.sum_eq_single (i₀ bH),
      Finset.sum_eq_single (i₀ (mul aH bH))]
    · have hGa : (G a : Matrix _ _ ℂ) (i₀ aH) (i₀ aH) = Complex.exp (g aH) := by
        simp only [G, ha, ↓reduceDIte, scalarGL_apply ha]; rfl
      have hGb : (G b : Matrix _ _ ℂ) (i₀ bH) (i₀ bH) = Complex.exp (g bH) := by
        simp only [G, hb, ↓reduceDIte, scalarGL_apply hb]; rfl
      have hGmul : (((G (mul aH bH).val)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)
          (i₀ (mul aH bH)) (i₀ (mul aH bH)) = (Complex.exp (g (mul aH bH)))⁻¹ := by
        simp only [G, (mul aH bH).property, ↓reduceDIte,
          scalarGL_inv_apply (mul aH bH).property]
      rw [hGa, hGb, hGmul]
      change Lval L' aH bH =
        Complex.exp (g aH) * Complex.exp (g bH) * (Complex.exp (g (mul aH bH)))⁻¹ * Lval L aH bH
      rw [hg aH bH, div_mul_cancel₀ _ (hLval_ne L hL.1 aH bH)]
    · intro k' _ hk'
      exact (hk' (by ext; have := k'.isLt; have := (mul aH bH).property; omega)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro j' _ hj'; exact (hj' (by ext; have := j'.isLt; omega)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro i' _ hi'; exact (hi' (by ext; have := i'.isLt; omega)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Specialization of `locallyRigidSingleBlockLSymbols_of_le_one` to finite group fusion tables
with arbitrary (possibly anomalous/twisted) `F`-symbols `F`. -/
theorem locallyRigidSingleBlockLSymbols_of_groupFusion {r : ℕ} {G : Type*} [Group G]
    (eG : G ≃ Fin r) {Nf : Fin r → Fin r → Fin r → ℕ}
    (hNf : ∀ a b c, Nf a b c = if c = eG (eG.symm a * eG.symm b) then 1 else 0)
    {m : Fin r → ℕ} (hm : ∀ a, m a ≤ 1) (F : FusionFSymbols Nf) :
    LocallyRigidSingleBlockLSymbols (SingleBlockCoupledPentagonLocus (m := m) F) :=
  locallyRigidSingleBlockLSymbols_of_le_one hm
    (isLeftCancellativeOnSupport_of_groupFusion eG Nf hNf m) F

end LocalRigidityLeOne

/-! ### Unconditional varying-bond phase invariance for `m ≤ 1` fusion actions -/

section PhaseInvarianceLeOne

/-- **Varying-bond `ActionLMatrixGaugeEquiv` invariance for `m ≤ 1` fusion actions:**
discharges `LocallyRigidSingleBlockLSymbols` in
`FusionPointwiseNormalMPSGroundPath.actionLMatrixGaugeEquiv_embedded_endpoints_of_locallyRigid`
whenever the ambient fusion synthesis maps satisfy `SatisfiesFusionSynthesisFMove WF F`,
`∀ a, m a ≤ 1`, and `IsLeftCancellativeOnSupport Nf m`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, line 1551); SPC11, §II.F.2. -/
theorem actionLMatrixGaugeEquiv_endpoints_of_le_one
    {r d₀ d₁ D₀ D₁ d : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ χ : Fin r → ℕ}
    (hχ : ∀ a, 0 < χ a) {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (hm : ∀ a, m a ≤ 1) (hCanc : IsLeftCancellativeOnSupport Nf m)
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    {E₀ : Matrix (Fin d) (Fin d₀) ℂ} {E₁ : Matrix (Fin d) (Fin d₁) ℂ}
    (emb₀ : FusionEndpointEmbedding A₀ O₀ WF₀ O WF E₀)
    (emb₁ : FusionEndpointEmbedding A₁ O₁ WF₁ O WF E₁)
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P)
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ (rotatePhysical E₀ A₀))
    (hEnd₁ : IsUniqueGroundLine h₁ (rotatePhysical E₁ A₁))
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a)) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_locallyRigid hχ VF WF hF emb₀ emb₁
    hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁
    (realizedSingleBlockLSymbols_subset_coupledPentagon VF WF hF hFmove)
    (locallyRigidSingleBlockLSymbols_of_le_one hm hCanc F)

/-- Specialization of `actionLMatrixGaugeEquiv_endpoints_of_le_one` where the ambient MPO blocks
are normal and pairwise gauge-phase-inequivalent, extracting `F = fusionFMatrix VF WF`
automatically. -/
theorem actionLMatrixGaugeEquiv_endpoints_of_le_one_of_isNormal
    {r d₀ d₁ D₀ D₁ d : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ χ : Fin r → ℕ}
    (hχ : ∀ a, 0 < χ a) {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (hm : ∀ a, m a ≤ 1) (hCanc : IsLeftCancellativeOnSupport Nf m)
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hO : ∀ a, Kraus.IsNormal (O a)) (hneO : MPSTensor.BlocksNotGaugePhaseEquiv O)
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {E₀ : Matrix (Fin d) (Fin d₀) ℂ} {E₁ : Matrix (Fin d) (Fin d₁) ℂ}
    (emb₀ : FusionEndpointEmbedding A₀ O₀ WF₀ O WF E₀)
    (emb₁ : FusionEndpointEmbedding A₁ O₁ WF₁ O WF E₁)
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P)
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ (rotatePhysical E₀ A₀))
    (hEnd₁ : IsUniqueGroundLine h₁ (rotatePhysical E₁ A₁))
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a)) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  actionLMatrixGaugeEquiv_endpoints_of_le_one hχ hm hCanc VF WF hF
    (satisfiesFusionSynthesisFMove_of_isNormal_separated hO hχ hneO VF WF hF)
    emb₀ emb₁ Q hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁

/-- Specialization of `actionLMatrixGaugeEquiv_endpoints_of_le_one` to finite group fusion tables
with `∀ a, m a ≤ 1` and arbitrary `F`-symbols (covering twisted/anomalous `Vec_G^ω`). -/
theorem actionLMatrixGaugeEquiv_endpoints_of_groupFusion
    {r d₀ d₁ D₀ D₁ d : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ χ : Fin r → ℕ}
    (hχ : ∀ a, 0 < χ a) {G : Type*} [Group G] (eG : G ≃ Fin r)
    {Nf : Fin r → Fin r → Fin r → ℕ}
    (hNf : ∀ a b c, Nf a b c = if c = eG (eG.symm a * eG.symm b) then 1 else 0)
    {m : Fin r → ℕ} (hm : ∀ a, m a ≤ 1)
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    {E₀ : Matrix (Fin d) (Fin d₀) ℂ} {E₁ : Matrix (Fin d) (Fin d₁) ℂ}
    (emb₀ : FusionEndpointEmbedding A₀ O₀ WF₀ O WF E₀)
    (emb₁ : FusionEndpointEmbedding A₁ O₁ WF₁ O WF E₁)
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P)
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ (rotatePhysical E₀ A₀))
    (hEnd₁ : IsUniqueGroundLine h₁ (rotatePhysical E₁ A₁))
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a)) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  actionLMatrixGaugeEquiv_endpoints_of_le_one hχ hm
    (isLeftCancellativeOnSupport_of_groupFusion eG Nf hNf m)
    VF WF hF hFmove emb₀ emb₁ Q hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁

end PhaseInvarianceLeOne

/-! ### Fixed-`F` pointwise exact-MPS phase equivalence and bidirectional classification -/

section FixedFPhaseEquivalence

/-- **Fixed-`F` pointwise exact-MPS phase equivalence:** refinement of
`IsSameFusionMPOPointwiseExactMPSPhase` requiring the common ambient fusion synthesis maps `WF`
to satisfy `SatisfiesFusionSynthesisFMove WF F` for the fixed fusion category `F`-symbols `F`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331). -/
def IsSameFusionMPOPointwiseExactMPSPhaseWithF {r d₀ d₁ D₀ D₁ : ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    (F : FusionFSymbols Nf)
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a))
    (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ) :
    Prop :=
  ∃ (d : ℕ) (χ : Fin r → ℕ) (_ : ∀ a, 0 < χ a) (O : ∀ a : Fin r, MPOTensor d (χ a))
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ),
    (∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) ∧
    SatisfiesFusionSynthesisFMove WF F ∧
    ∃ (E₀ : Matrix (Fin d) (Fin d₀) ℂ) (E₁ : Matrix (Fin d) (Fin d₁) ℂ),
      Nonempty (FusionEndpointEmbedding A₀ O₀ WF₀ O WF E₀) ∧
      Nonempty (FusionEndpointEmbedding A₁ O₁ WF₁ O WF E₁) ∧
      ∃ P : FusionMPOSymmetricGappedPath O
          (LinearMap.toMatrix' (parentInteraction (rotatePhysical E₀ A₀) 2))
          (LinearMap.toMatrix' (parentInteraction (rotatePhysical E₁ A₁) 2)),
        Nonempty (FusionPointwiseNormalMPSGroundPath P)

/-- Forgetting the ambient `F`-move yields `IsSameFusionMPOPointwiseExactMPSPhase`. -/
theorem IsSameFusionMPOPointwiseExactMPSPhaseWithF.toPhase {r d₀ d₁ D₀ D₁ : ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf}
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    (h : IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    IsSameFusionMPOPointwiseExactMPSPhase A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  rcases h with ⟨d, χ, hχ, O, VF, WF, hF, -, E₀, E₁, emb₀, emb₁, P, Q⟩
  exact ⟨d, χ, hχ, O, VF, WF, hF, E₀, E₁, emb₀, emb₁, P, Q⟩

private theorem isUniqueGroundLine_parent_isometry {d₀ d D : ℕ} [NeZero D]
    {A : MPSTensor d₀ D} {E : Matrix (Fin d) (Fin d₀) ℂ}
    (hIso : Eᴴ * E = 1) (hInj : Kraus.IsInjective A) :
    IsUniqueGroundLine (LinearMap.toMatrix' (parentInteraction (rotatePhysical E A) 2))
      (rotatePhysical E A) := by
  have hInj' := isInjective_kraus_isometry A E hIso hInj
  intro N hN; have : NeZero N := ⟨by omega⟩
  have hHpos : (Interaction.translationInvariant N
      (LinearMap.toMatrix' (parentInteraction (rotatePhysical E A) 2))).hamiltonian.PosSemidef :=
    Interaction.posSemidef_hamiltonian fun _ ↦ Matrix.LE.le.posSemidef
      (Interaction.translationInvariant_term_nonneg
        (posSemidef_toMatrix'_parentInteraction (rotatePhysical E A) 2).nonneg _)
  have hker := hamiltonian_translationInvariant_parent_groundSpace_eq_span_mpv
    (rotatePhysical E A) hInj' hN
  have h0mem : (0 : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N
      (LinearMap.toMatrix' (parentInteraction (rotatePhysical E A) 2))).hamiltonian := by
    rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    obtain ⟨σ, hσ⟩ := exists_mpv_ne_zero_of_isInjective hInj' (by omega : 0 < N)
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := WithLp.toLp 2 (mpv (N := N) (rotatePhysical E A))) ⟨?_, fun hz ↦
        hσ (congrFun (congrArg WithLp.ofLp hz) σ)⟩
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    exact LinearMap.mem_ker.mp (hker.symm ▸ Submodule.mem_span_singleton_self _)
  refine ⟨0, h0mem, fun z hz ↦ (RCLike.nonneg_iff.mp (show (0 : ℂ) ≤ z from
    (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hHpos).2 hz)).1, ?_⟩
  rw [Complex.ofReal_zero, zero_smul, sub_zero]; exact hker

/-- **General necessity of `ActionLMatrixGaugeEquiv` for fixed-`F` pointwise exact-MPS phases
under local Ocneanu rigidity of `SingleBlockCoupledPentagonLocus F`.** -/
theorem IsSameFusionMPOPointwiseExactMPSPhaseWithF.actionLMatrixGaugeEquiv_of_locallyRigid
    {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {m : Fin r → ℕ}
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a))
    (hRigid : LocallyRigidSingleBlockLSymbols (SingleBlockCoupledPentagonLocus (m := m) F))
    (hPhase : IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  rcases hPhase with
    ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  exact Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_locallyRigid hχ VF WF hF emb₀ emb₁
    hInj₀.isNormal hInj₁.isNormal
    (isUniqueGroundLine_parent_isometry emb₀.isometry hInj₀)
    (isUniqueGroundLine_parent_isometry emb₁.isometry hInj₁) hAct₀ hAct₁
    (realizedSingleBlockLSymbols_subset_coupledPentagon VF WF hF hFmove) hRigid

/-- **Unconditional necessity of `ActionLMatrixGaugeEquiv` for `m ≤ 1` fixed-`F` pointwise
exact-MPS phases** (including all twisted/anomalous group fusion categories `Vec_G^ω`).
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, line 1551); SPC11, §II.F.2. -/
theorem IsSameFusionMPOPointwiseExactMPSPhaseWithF.actionLMatrixGaugeEquiv_of_le_one
    {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {m : Fin r → ℕ}
    (hm : ∀ a, m a ≤ 1) (hCanc : IsLeftCancellativeOnSupport Nf m)
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a))
    (hPhase : IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  hPhase.actionLMatrixGaugeEquiv_of_locallyRigid hInj₀ hInj₁ hAct₀ hAct₁
    (locallyRigidSingleBlockLSymbols_of_le_one hm hCanc F)

private theorem satisfiesFusionSynthesisFMove_mixedEndpointMPOFusionSynthesis
    {r : ℕ} {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {F : FusionFSymbols Nf}
    (hF₀ : SatisfiesFusionSynthesisFMove WF₀ F)
    (hF₁ : SatisfiesFusionSynthesisFMove WF₁ F) :
    SatisfiesFusionSynthesisFMove
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ)) F := by
  intro a b c e f μ ν xa xb xc z
  obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective xa
  obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective xb
  obtain ⟨sc, rfl⟩ := finSumFinEquiv.surjective xc
  obtain ⟨sz, rfl⟩ := finSumFinEquiv.surjective z
  have hEntry : ∀ {x y w : Fin r} (α : Fin (Nf x y w))
      (sx : Fin (χ₀ x) ⊕ Fin (χ₁ x)) (sy : Fin (χ₀ y) ⊕ Fin (χ₁ y))
      (sw : Fin (χ₀ w) ⊕ Fin (χ₁ w)),
      mixedEndpointMPOFusionSynthesis (WF₀ x y w α) (WF₁ x y w α)
          (finProdFinEquiv (finSumFinEquiv sx, finSumFinEquiv sy)) (finSumFinEquiv sw) =
        mixedEndpointFusionSynthesis (WF₀ x y w α) (WF₁ x y w α) (sx, sy) sw :=
    fun α sx sy sw ↦ by simp [mixedEndpointMPOFusionSynthesis, mixedEndpointActedEquiv]
  simp_rw [← finSumFinEquiv.sum_comp, hEntry, Fintype.sum_sum_type]
  cases sa <;> cases sb <;> cases sc <;> cases sz <;>
    simp only [mixedEndpointFusionSynthesis, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      zero_add]
  · exact hF₀ a b c e f μ ν _ _ _ _
  · exact hF₁ a b c e f μ ν _ _ _ _

/-- **Fixed-`F` general fusion-category sufficiency from `ActionLMatrixGaugeEquiv` (multiplicity
one, scalar physical Gram):** upgrades `isSameFusionMPOPointwiseExactMPSPhase_of_scalarGram` to
`IsSameFusionMPOPointwiseExactMPSPhaseWithF F` whenever both endpoint fusion synthesis families
satisfy `SatisfiesFusionSynthesisFMove _ F`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 593–605 and 1582–1692). -/
theorem isSameFusionMPOPointwiseExactMPSPhaseWithF_of_scalarGram
    {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {m : Fin r → ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a))
    (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hA₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a))
    (hFmove₀ : SatisfiesFusionSynthesisFMove WF₀ F)
    (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ F)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ a, m a = 1)
    {dual : Fin r → Fin r} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily O₀ dual) (hAdj₁ : IsPeriodicAdjointFamily O₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (hL : ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a)) :
    IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  have h1 : ∀ a (_ : Fin 1), IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
      (fun _ : (_ : Fin 1) × Fin (m a) ↦ A₁) (fun q ↦ VA₁ a q.2) (fun q ↦ WA₁ a q.2) :=
    fun a _ ↦ ⟨fun q ↦ (hA₁ a).retract q.2,
      fun q₁ q₂ hq ↦ (hA₁ a).orthogonal q₁.2 q₂.2 fun h2 ↦ hq (by
        cases q₁; cases q₂; exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h2)),
      fun p ↦ by rw [(hA₁ a).letter p, Fintype.sum_sigma, Fin.sum_univ_one]⟩
  obtain ⟨VA₁b, WA₁b, hA₁b, hLb⟩ := exists_regauged_actionLMatrix_eq_of_gaugeEquiv
    (O₁ := O₁) (A₁ := fun _ : Fin 1 ↦ A₁) h1 hL
  let VA₁' := fun a ↦ VA₁b a 0 0
  let WA₁' := fun a ↦ WA₁b a 0 0
  have hA₁' : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁' a) (WA₁' a) := fun a ↦
    ⟨fun i ↦ (hA₁b a 0).retract ⟨0, i⟩,
     fun i j hij ↦
       (hA₁b a 0).orthogonal ⟨0, i⟩ ⟨0, j⟩ fun h' ↦ hij (by simpa using h'),
     fun p ↦ by rw [(hA₁b a 0).letter p, Fintype.sum_sigma, Fin.sum_univ_one]⟩
  have hL' : ∀ a b,
      actionLMatrix (D := fun _ : Fin 1 ↦ D₀) (M := fun c _ _ ↦ m c) WF₀
          (fun c _ _ ↦ VA₀ c) (fun c _ _ ↦ WA₀ c) a b 0 0 =
        actionLMatrix (D := fun _ : Fin 1 ↦ D₁) (M := fun c _ _ ↦ m c) WF₁
          (fun c _ _ ↦ VA₁' c) (fun c _ _ ↦ WA₁' c) a b 0 0 := fun a b ↦ by
    rw [show (fun c (_ _ : Fin 1) ↦ VA₁' c) = VA₁b from
          funext fun _ ↦ funext fun x ↦ funext fun y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y],
        show (fun c (_ _ : Fin 1) ↦ WA₁' c) = WA₁b from
          funext fun _ ↦ funext fun x ↦ funext fun y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y]]
    exact hLb a b 0 0
  have hstar := union_adjoint_arbitraryPhysicalMixedMPO_of_scalarGram A₀ A₁ O₀ O₁
    VA₀ VA₁' WA₀ WA₁' hlam₀ hlam₁ hGram₀ hGram₁ hm hA₀ hA₁' hdual
    hAdj₀ hAdj₁ hNorm₀ hNorm₁ hDim₀ hDim₁
  exact ⟨(((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁, fun a ↦ χ₀ a + χ₁ a,
    fun a ↦ Nat.add_pos_left (hDim₀ a) (χ₁ a),
    fun a ↦ arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a)
      (VA₀ a) (VA₁' a) (WA₀ a) (WA₁' a),
    fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ),
    fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ),
    fun a b ↦ isBiorthogonalDecomposition_arbitraryPhysicalMixedMPO O₀ O₁ A₀ A₁
      VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁' WA₁' hF₀ hA₀ hF₁ hA₁' hInj₀ hInj₁
      (NeZero.pos D₀) (NeZero.pos D₁) a b (hL' a b),
    satisfiesFusionSynthesisFMove_mixedEndpointMPOFusionSynthesis hFmove₀ hFmove₁,
    commonPhysicalEmbeddingLeft d₁ D₁ A₀, commonPhysicalEmbeddingRight d₀ D₀ A₁,
    ⟨fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left A₀ A₁ O₀ O₁
      WF₀ WF₁ VA₀ VA₁' WA₀ WA₁' hInj₀ hA₀⟩,
    ⟨fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right A₀ A₁ O₀ O₁
      WF₀ WF₁ VA₀ VA₁' WA₀ WA₁' hInj₁ hA₁'⟩,
    (arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁' WA₀ WA₁'
      hInj₀ hInj₁ hA₀ hA₁' hstar).toFusionGappedPath,
    ⟨arbitraryPhysicalMixedCanonicalParentPath_toFusionPointwise A₀ A₁ O₀ O₁
      VA₀ VA₁' WA₀ WA₁' hInj₀ hInj₁ hA₀ hA₁' hstar⟩⟩

/-- **Complete bidirectional varying-bond pointwise exact-MPS phase classification for `m = 1`
left-cancellative fusion categories with fixed `F`-symbols** (including arbitrary twisted/anomalous
`Vec_G^ω`): two one-site injective scalar-Gram endpoints with multiplicity-one periodic-adjoint
normal MPOs lie in the same fixed-`F` pointwise exact-MPS phase if and only if their action
`L`-matrices are gauge-equivalent.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 593–605 and 1240–1692). -/
theorem isSameFusionMPOPointwiseExactMPSPhaseWithF_iff_actionLMatrixGaugeEquiv_of_scalarGram
    {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {m : Fin r → ℕ}
    (hCanc : IsLeftCancellativeOnSupport Nf m)
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a))
    (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hA₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a))
    (hFmove₀ : SatisfiesFusionSynthesisFMove WF₀ F)
    (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ F)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ a, m a = 1)
    {dual : Fin r → Fin r} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily O₀ dual) (hAdj₁ : IsPeriodicAdjointFamily O₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a) :
    IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ ↔
      ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
        (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
        WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  ⟨fun h ↦
     h.actionLMatrixGaugeEquiv_of_le_one (fun a ↦ (hm a).le) hCanc hInj₀ hInj₁ hA₀ hA₁,
   fun hL ↦ isSameFusionMPOPointwiseExactMPSPhaseWithF_of_scalarGram A₀ A₁ O₀ O₁
     VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hInj₀ hInj₁ hF₀ hA₀ hF₁ hA₁
     hFmove₀ hFmove₁ hlam₀ hlam₁ hGram₀ hGram₁ hm hdual hAdj₀ hAdj₁
     hNorm₀ hNorm₁ hDim₀ hDim₁ hL⟩

end FixedFPhaseEquivalence

end MPSTensor.MPOSymmetry
