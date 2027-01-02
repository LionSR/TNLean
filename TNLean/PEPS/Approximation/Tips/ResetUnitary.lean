/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.TwistedFilter
public import QICLean.ManyBody.Entropy.RegionalReset
import TNLean.PEPS.Approximation.DoubledHamiltonian.SupportedPhysicalBufferGaussian
import QICLean.ManyBody.Sites.SupportedUnitary
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.L2OpNormReindex

/-!
# A two-copy reset from a sum of spatial errors

The size parameter `L` here sets the precision. There is no upper
bound on either the size of the sample or the sizes of the cores.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

open GaussianFilter
open scoped Kronecker

/-- Coefficient of the information and logarithmic precision budget. -/
noncomputable def slope (v Δ a : ℝ) := 2 * (v * resetCutoff Δ a + 15 + a)

/-- Error constant for the polar unitary. -/
noncomputable def prefactor (Δ a : ℝ) := 2 * (4 * (1 + resetCutoff Δ a) + 3)

variable {H : Matrix (V → Fin q) (V → Fin q) ℂ} {v b Δ a E : ℝ} {d : V → V → ℝ}
  {A C X Y : Finset V} {r : V → ℝ} {Ω : EuclideanSpace ℂ (V → Fin q)} {L : ℕ}

/-- After a weighted reset the unitary avoids both cores exactly. -/
theorem Collar.reset (hc : Collar d A C X Y r) (hH : H.IsHermitian)
    (hp : Propagates (reindex (pack V q) (pack V q) (doubledHamiltonian H)) d v)
    (hv : 0 ≤ v) (hΩ : ‖Ω‖ = 1) (hg : IsGapped H E Δ)
    (hs : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (hb : 0 ≤ b) (hi : regionMutualInformation Ω A C ≤ b) (ha : 0 ≤ a) (hL : 1 ≤ L)
    (hw : ∑ x ∈ X ∪ Y, Real.exp (-r x) ≤
      Real.exp (-(1 / 2) * ⌈slope v Δ a * (1 + b + Real.log L)⌉₊)) :
    let p := pack V q
    let ψ : (V → Fin (q * q)) → ℂ := fun c ↦ Ω (p.symm c).1 * Ω (p.symm c).2
    ∃ U ∈ unitaryGroup (V → Fin (q * q)) ℂ,
      U ∈ supportedOperators (fun _ ↦ Fin (q * q)) (X ∪ Y)ᶜ ∧
      ‖WithLp.toLp 2 (U *ᵥ ψ) - WithLp.toLp 2 (exchange q A *ᵥ ψ)‖ ≤
        prefactor Δ a * (L : ℝ) ^ (-a) := by
  intro p ψ
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hk : v * resetCutoff Δ a + 15 + a ≤ 1 / 2 * slope v Δ a := by
    unfold slope; linarith
  have h := reset_localized_filter_of_supported_gaussian.{0, 0}
    (Cg := 4) (cJ := 0) (n := 1) hΔ ha (by norm_num) le_rfl zero_le_one
    (one_le_pow₀ hl) hL hk A C hc.disjoint p H E Ω hH hΩ hg hs b hb hi
    (· ∈ supportedOperators (fun _ ↦ Fin (q * q)) (X ∪ Y)ᶜ)
  refine Exists.elim (h ?_).2.2 ?_
  swap
  · rintro z ⟨M, hz, hm, -, hf, hr⟩
    obtain ⟨U, hu, hs', he⟩ := exists_supported_unitary_of_two_sided
      (ψ := WithLp.toLp 2 ψ) (φ := WithLp.toLp 2 (exchange q A *ᵥ ψ)) hm hb hz hf hr
    exact ⟨U, hu, hs', by simpa [prefactor] using he⟩
  intro P s g pr KH F B η T W _ Z
  have hz : Z ∈ supportedOperators (fun _ ↦ Fin (q * q)) (A ∪ C)ᶜ := by
    dsimp only [Z, g, s, P, p, pack]
    rw [reindex_physicalBuffer_eq_place q A C hc.disjoint W]
    exact place_mem_supportedOperators _
  have hn : ‖Z‖ ≤ ‖W‖ := (l2_opNorm_reindex (g.symm.trans p) (g.symm.trans p) _).trans_le
    (l2_opNorm_one_kronecker_le W)
  obtain ⟨M, hm, hn', he⟩ := hc.filter hH hp hv η T hz
  refine ⟨M, hm, hn'.trans hn, he.trans ?_⟩
  rw [zero_mul, zero_mul, add_zero, mul_one, mul_one, sub_eq_add_neg, ← neg_mul,
    Real.exp_add, ← mul_assoc (‖W‖ * 4) (Real.exp _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by norm_num))
    (Real.exp_pos _).le) hw (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (by positivity)

end TNLean.PEPS.Approximation.Tips
