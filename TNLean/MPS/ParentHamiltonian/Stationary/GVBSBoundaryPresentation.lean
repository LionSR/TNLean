/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalFaithfulSupport
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.PrimitiveQuasiLocalUniqueness
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableTranslationInvariance
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Raw GVBS boundary-limit presentations and normalized coordinate forms

This module encodes the raw Generalized Valence Bond Solid (GVBS) boundary-limit
presentation of Nachtergaele, arXiv:cond-mat/9410110, Section 1, equation (1.1),
and Section 3, equations (3.1)--(3.5), without assuming normalization,
stationarity, irreducibility, or faithfulness of the generating data.

Given a linear map $W : \mathbb{C}^d \to \mathbb{C}^k \otimes \mathbb{C}^k$ and a
bond vector $\phi \in \mathbb{C}^k \otimes \mathbb{C}^k$, the one-site Heisenberg
transfer operator $\mathbb{E}_A(B) = (\operatorname{id}_{M_k} \otimes \Phi)(W A W^* \otimes B)$
is expressed identically in Kraus coordinates $K_s = M_\phi^T W_s^*$ and its
forward-word transpose $T_s = K_s^T$. Under this exact transpose duality, every
finite-chain GVBS expectation with positive semidefinite boundary matrices
$P, Q \ge 0$ is supported in the open-boundary space $G_T(n)$ with no site
reversal. Consequently any translation-invariant quasi-local state obtained as a
boundary limit (3.1) assigns expectation one to every finite-interval support
projection of $T$.

Conversely, any faithful normalized stationary MPS tensor $(A, \rho)$ with
$\sum_s A_s^* A_s = I$, $\rho > 0$, $\operatorname{Tr}\rho = 1$, and
$\sum_s A_s \rho A_s^* = \rho$ admits a literal GVBS triple $(W', \phi')$
satisfying both normalization equations (3.2a) and (3.2b) and reproducing all
finite-interval expectations via (3.5) with unit denominator and trivial
boundary matrices.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 1, lines 789--840, and
Section 3, equations (3.1)--(3.5) and (defEA), lines 1387--1451.
-/

open MPTensor SpinChain Filter
open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder Topology

namespace MPSTensor

variable {d k D : ℕ}

private theorem conjTranspose_transpose_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    (Mᵀ)ᴴ = (Mᴴ)ᵀ := by
  ext i j
  rfl

private theorem trace_mul_adjointMap_eq_trace_map_mul {α : Type*} [Fintype α]
    (K : MPTensor α (Fin k)) (U V : Matrix (Fin k) (Fin k) ℂ) :
    Matrix.trace (U * Kraus.adjointMap K V) = Matrix.trace (Kraus.map K U * V) := by
  rw [Matrix.trace_mul_comm U (Kraus.adjointMap K V),
    ← Kraus.trace_mul_map_eq_trace_adjointMap_mul K V U, Matrix.trace_mul_comm]

/-- Raw Generalized Valence Bond Solid (GVBS) generating data consisting of a
linear map $W : \mathbb{C}^d \to \mathbb{C}^k \otimes \mathbb{C}^k$ and a bond
vector $\phi \in \mathbb{C}^k \otimes \mathbb{C}^k$. No normalization,
stationarity, or faithfulness condition is imposed.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 1, lines 794--796, and
Section 3, lines 1398--1401. -/
structure GVBSData (d k : ℕ) where
  /-- The site map $W : \mathbb{C}^d \to \mathbb{C}^k \otimes \mathbb{C}^k$. -/
  siteMap : Matrix (Fin k × Fin k) (Fin d) ℂ
  /-- The bond vector $\phi \in \mathbb{C}^k \otimes \mathbb{C}^k$. -/
  bondVec : Fin k × Fin k → ℂ

namespace GVBSData

/-- The matrix $M_\phi \in M_k(\mathbb{C})$ representing the bond vector
$\phi \in \mathbb{C}^k \otimes \mathbb{C}^k$. -/
def bondMatrix (φ : Fin k × Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun a b => φ (a, b)

/-- The $s$-th $k \times k$ matrix slice $W_s$ of `G.siteMap`. -/
def siteSlice (G : GVBSData d k) (s : Fin d) : Matrix (Fin k) (Fin k) ℂ :=
  fun a b => G.siteMap (a, b) s

/-- The bond functional $\Phi(X) = \langle \phi \mid X \phi \rangle$ on
$M_k \otimes M_k$. Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3,
lines 1423--1424. -/
def bondFunctional (φ : Fin k × Fin k → ℂ)
    (X : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) : ℂ :=
  ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k, star (φ p) * X p q * φ q

/-- The virtual matrix $\tilde P = (M_\phi^* P M_\phi)^T$ representing the left
boundary contraction $\Phi(P \otimes B) = \operatorname{Tr}(\tilde P B)$. -/
def leftBondDensity (φ : Fin k × Fin k → ℂ) (P : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  ((bondMatrix φ)ᴴ * P * bondMatrix φ)ᵀ

/-- The virtual density matrix $\rho_\phi = (M_\phi^* M_\phi)^T$ representing
the state $B \mapsto \langle \phi \mid (I_k \otimes B)\phi \rangle$.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, lines 1441--1442. -/
def bondStateDensity (φ : Fin k × Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  leftBondDensity φ 1

/-- Left boundary contraction preserves positive semidefiniteness. -/
theorem leftBondDensity_posSemidef (φ : Fin k × Fin k → ℂ)
    {P : Matrix (Fin k) (Fin k) ℂ} (hP : P.PosSemidef) :
    (leftBondDensity φ P).PosSemidef :=
  (hP.conjTranspose_mul_mul_same (bondMatrix φ)).transpose

/-- The bond functional on a Kronecker product is a trace against
`leftBondDensity`. -/
theorem bondFunctional_kronecker (φ : Fin k × Fin k → ℂ)
    (P B : Matrix (Fin k) (Fin k) ℂ) :
    bondFunctional φ (P ⊗ₖ B) = Matrix.trace (leftBondDensity φ P * B) := by
  have hL : bondFunctional φ (P ⊗ₖ B) =
      ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k,
        star (φ (a, b)) * P a c * B b d * φ (c, d) := by
    simp only [bondFunctional, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have hR : Matrix.trace (leftBondDensity φ P * B) =
      ∑ d : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ a : Fin k,
        star (φ (a, b)) * P a c * B b d * φ (c, d) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, leftBondDensity,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, bondMatrix, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
  rw [hL, hR]
  let e : (Fin k × Fin k × Fin k × Fin k) ≃ (Fin k × Fin k × Fin k × Fin k) :=
    { toFun := fun ⟨a, b, c, d⟩ => ⟨d, b, c, a⟩
      invFun := fun ⟨d, b, c, a⟩ => ⟨a, b, c, d⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
    (fun p : Fin k × Fin k × Fin k × Fin k =>
      star (φ (p.1, p.2.1)) * P p.1 p.2.2.1 * B p.2.1 p.2.2.2 * φ (p.2.2.1, p.2.2.2))
    (fun q : Fin k × Fin k × Fin k × Fin k =>
      star (φ (q.2.2.2, q.2.1)) * P q.2.2.2 q.2.2.1 * B q.2.1 q.1 * φ (q.2.2.1, q.1))
    (fun ⟨_, _, _, _⟩ => rfl)

/-- The one-site Heisenberg transfer operator
$\mathbb{E}_A(B) = (\operatorname{id}_{M_k} \otimes \Phi)(W A W^* \otimes B)$.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equation (3.3),
lines 1436--1440. -/
def heisenbergSiteMap (G : GVBSData d k) (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun a a' =>
    ∑ b : Fin k, ∑ c : Fin k, ∑ b' : Fin k, ∑ c' : Fin k,
      star (G.bondVec (b, c)) * (G.siteMap * A * G.siteMapᴴ) (a, b) (a', b') *
        B c c' * G.bondVec (b', c')

/-- The left-hand side $(\Phi \otimes \operatorname{id}_{M_k})(I_k \otimes W I_d W^*)$
of Nachtergaele's second normalization condition (3.2b).
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equation (3.2b),
lines 1419--1421. -/
def dualNormalizationMatrix (G : GVBSData d k) : Matrix (Fin k) (Fin k) ℂ :=
  fun b b' =>
    ∑ a : Fin k, ∑ c : Fin k, ∑ c' : Fin k,
      star (G.bondVec (a, c)) *
        (G.siteMap * (1 : Matrix (Fin d) (Fin d) ℂ) * G.siteMapᴴ) (c, b) (c', b') *
        G.bondVec (a, c')

/-- The Heisenberg Kraus slices $K_s = M_\phi^T W_s^*$ extracted directly from
raw GVBS data $(W, \phi)$. -/
def heisenbergTensor (G : GVBSData d k) : MPSTensor d k :=
  fun s => (bondMatrix G.bondVec)ᵀ * (G.siteSlice s)ᴴ

/-- The forward-word MPS tensor $T_s = K_s^T$ whose open-boundary spaces carry
the local supports of finite-chain GVBS states without site reversal. -/
def forwardTensor (G : GVBSData d k) : MPSTensor d k :=
  fun s => (G.heisenbergTensor s)ᵀ

/-- Matrix formula for `dualNormalizationMatrix` in terms of `siteSlice` and
`bondMatrix`. -/
theorem dualNormalizationMatrix_eq_sum (G : GVBSData d k) :
    G.dualNormalizationMatrix =
      ∑ s : Fin d,
        (G.siteSlice s)ᵀ * ((bondMatrix G.bondVec)ᴴ * bondMatrix G.bondVec) *
          ((G.siteSlice s)ᵀ)ᴴ := by
  ext b b'
  have h1 : G.dualNormalizationMatrix b b' =
      ∑ a : Fin k, ∑ c : Fin k, ∑ c' : Fin k, ∑ s : Fin d,
        star (G.bondVec (a, c)) * G.bondVec (a, c') *
          G.siteSlice s c b * star (G.siteSlice s c' b') := by
    simp only [dualNormalizationMatrix, Matrix.mul_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply, siteSlice, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun s _ => by ring
  have h2 : (∑ s : Fin d,
      (G.siteSlice s)ᵀ * ((bondMatrix G.bondVec)ᴴ * bondMatrix G.bondVec) *
        ((G.siteSlice s)ᵀ)ᴴ) b b' =
      ∑ s : Fin d, ∑ c' : Fin k, ∑ c : Fin k, ∑ a : Fin k,
        star (G.bondVec (a, c)) * G.bondVec (a, c') *
          G.siteSlice s c b * star (G.siteSlice s c' b') := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, bondMatrix, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c' _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2]
  let e : (Fin k × Fin k × Fin k × Fin d) ≃ (Fin d × Fin k × Fin k × Fin k) :=
    { toFun := fun ⟨a, c, c', s⟩ => ⟨s, c', c, a⟩
      invFun := fun ⟨s, c', c, a⟩ => ⟨a, c, c', s⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
    (fun p : Fin k × Fin k × Fin k × Fin d =>
      star (G.bondVec (p.1, p.2.1)) * G.bondVec (p.1, p.2.2.1) *
        G.siteSlice p.2.2.2 p.2.1 b * star (G.siteSlice p.2.2.2 p.2.2.1 b'))
    (fun q : Fin d × Fin k × Fin k × Fin k =>
      star (G.bondVec (q.2.2.2, q.2.2.1)) * G.bondVec (q.2.2.2, q.2.1) *
        G.siteSlice q.1 q.2.2.1 b * star (G.siteSlice q.1 q.2.1 b'))
    (fun ⟨_, _, _, _⟩ => rfl)

/-- Exact Kraus representation of the one-site GVBS Heisenberg map (3.3):
$\mathbb{E}_A(B) = \sum_{s,t} A_{st} K_s^* B K_t$.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.3) and
(defEA), lines 1436--1450. -/
theorem heisenbergSiteMap_eq_kraus (G : GVBSData d k)
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin k) (Fin k) ℂ) :
    G.heisenbergSiteMap A B =
      ∑ s : Fin d, ∑ t : Fin d,
        A s t • ((G.heisenbergTensor s)ᴴ * B * G.heisenbergTensor t) := by
  ext a a'
  have hterm (s t : Fin d) :
      ((G.heisenbergTensor s)ᴴ * B * G.heisenbergTensor t) a a' =
        ∑ b : Fin k, ∑ c : Fin k, ∑ b' : Fin k, ∑ c' : Fin k,
          star (G.bondVec (b, c)) * (G.siteSlice s a b * star (G.siteSlice t a' b')) *
            B c c' * G.bondVec (b', c') := by
    have hK : ∀ u : Fin d, ∀ c x : Fin k,
        G.heisenbergTensor u c x = ∑ b : Fin k, G.bondVec (b, c) * star (G.siteSlice u x b) := by
      intro u c x
      simp only [heisenbergTensor, Matrix.mul_apply, Matrix.transpose_apply, bondMatrix,
        Matrix.conjTranspose_apply, RCLike.star_def]
    have hR : ((G.heisenbergTensor s)ᴴ * B * G.heisenbergTensor t) a a' =
        ∑ c' : Fin k, ∑ b' : Fin k, ∑ c : Fin k, ∑ b : Fin k,
          star (G.bondVec (b, c)) * (G.siteSlice s a b * star (G.siteSlice t a' b')) *
            B c c' * G.bondVec (b', c') := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK, star_sum, star_mul',
        star_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun b' _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hR]
    let e : (Fin k × Fin k × Fin k × Fin k) ≃ (Fin k × Fin k × Fin k × Fin k) :=
      { toFun := fun ⟨c', b', c, b⟩ => ⟨b, c, b', c'⟩
        invFun := fun ⟨b, c, b', c'⟩ => ⟨c', b', c, b⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
      (fun p : Fin k × Fin k × Fin k × Fin k =>
        star (G.bondVec (p.2.2.2, p.2.2.1)) *
          (G.siteSlice s a p.2.2.2 * star (G.siteSlice t a' p.2.1)) *
          B p.2.2.1 p.1 * G.bondVec (p.2.1, p.1))
      (fun q : Fin k × Fin k × Fin k × Fin k =>
        star (G.bondVec (q.1, q.2.1)) *
          (G.siteSlice s a q.1 * star (G.siteSlice t a' q.2.2.1)) *
          B q.2.1 q.2.2.2 * G.bondVec (q.2.2.1, q.2.2.2))
      (fun ⟨_, _, _, _⟩ => rfl)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hterm, Finset.mul_sum]
  have hsite (b b' : Fin k) :
      (G.siteMap * A * G.siteMapᴴ) (a, b) (a', b') =
        ∑ s : Fin d, ∑ t : Fin d,
          A s t * (G.siteSlice s a b * star (G.siteSlice t a' b')) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, siteSlice, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  simp only [heisenbergSiteMap, hsite, Finset.mul_sum, Finset.sum_mul]
  let e : ((Fin k × Fin k × Fin k × Fin k) × (Fin d × Fin d)) ≃
      ((Fin d × Fin d) × (Fin k × Fin k × Fin k × Fin k)) :=
    Equiv.prodComm _ _
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
    (fun p : (Fin k × Fin k × Fin k × Fin k) × (Fin d × Fin d) =>
      star (G.bondVec (p.1.1, p.1.2.1)) *
        (A p.2.1 p.2.2 * (G.siteSlice p.2.1 a p.1.1 * star (G.siteSlice p.2.2 a' p.1.2.2.1))) *
        B p.1.2.1 p.1.2.2.2 * G.bondVec (p.1.2.2.1, p.1.2.2.2))
    (fun q : (Fin d × Fin d) × (Fin k × Fin k × Fin k × Fin k) =>
      A q.1.1 q.1.2 *
        (star (G.bondVec (q.2.1, q.2.2.1)) *
          (G.siteSlice q.1.1 a q.2.1 * star (G.siteSlice q.1.2 a' q.2.2.2.1)) *
          B q.2.2.1 q.2.2.2.2 * G.bondVec (q.2.2.2.1, q.2.2.2.2)))
    (fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => by dsimp [e]; ring)

/-- At the identity observable, the one-site GVBS map is the Heisenberg Kraus
adjoint map $\mathbb{E}_{I_d}(B) = \sum_s K_s^* B K_s$. -/
theorem heisenbergSiteMap_one_eq_adjointMap (G : GVBSData d k)
    (B : Matrix (Fin k) (Fin k) ℂ) :
    G.heisenbergSiteMap 1 B = Kraus.adjointMap G.heisenbergTensor B := by
  rw [heisenbergSiteMap_eq_kraus]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Kraus.adjointMap_apply]

/-- Nachtergaele's first normalization condition (3.2a) is equivalent to
left-canonical normalization of the extracted Heisenberg tensor.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equation (3.2a),
lines 1414--1416. -/
theorem heisenbergSiteMap_one_one_eq_one_iff_isLeftCanonical (G : GVBSData d k) :
    G.heisenbergSiteMap 1 1 = 1 ↔ IsLeftCanonical G.heisenbergTensor := by
  rw [heisenbergSiteMap_one_eq_adjointMap]
  simp only [Kraus.adjointMap_apply, Matrix.mul_one, IsLeftCanonical, Kraus.IsTP]

/-- Pushing the bond state density through `G.heisenbergTensor` yields the
left bond density of `G.dualNormalizationMatrix`. -/
theorem map_bondStateDensity_eq_leftBondDensity_dualNormalization (G : GVBSData d k) :
    Kraus.map G.heisenbergTensor (bondStateDensity G.bondVec) =
      leftBondDensity G.bondVec G.dualNormalizationMatrix := by
  rw [dualNormalizationMatrix_eq_sum, leftBondDensity, Matrix.mul_sum, Finset.sum_mul,
    Matrix.transpose_sum, Kraus.map_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [heisenbergTensor, bondStateDensity, leftBondDensity, Matrix.mul_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.transpose_mul,
    Matrix.transpose_transpose, conjTranspose_transpose_eq, Matrix.mul_assoc]

/-- Trace duality between the one-site GVBS transfer map and
`dualNormalizationMatrix`: for every matrix $B$,
$\operatorname{Tr}(\rho_\phi \mathbb{E}_{I_d}(B)) =
\Phi((\Phi \otimes \mathrm{id})(I \otimes W W^*) \otimes B)$. -/
theorem trace_bondStateDensity_heisenbergSiteMap_one (G : GVBSData d k)
    (B : Matrix (Fin k) (Fin k) ℂ) :
    Matrix.trace (bondStateDensity G.bondVec * G.heisenbergSiteMap 1 B) =
      bondFunctional G.bondVec (G.dualNormalizationMatrix ⊗ₖ B) := by
  rw [bondFunctional_kronecker, heisenbergSiteMap_one_eq_adjointMap,
    trace_mul_adjointMap_eq_trace_map_mul,
    map_bondStateDensity_eq_leftBondDensity_dualNormalization]

/-- Nachtergaele's second normalization condition (3.2b) implies stationarity of
the bond state density $\rho_\phi$ under the extracted Heisenberg tensor.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equation (3.2b),
lines 1419--1425. -/
theorem map_bondStateDensity_eq_of_dualNormalization_eq_one (G : GVBSData d k)
    (hDual : G.dualNormalizationMatrix = 1) :
    Kraus.map G.heisenbergTensor (bondStateDensity G.bondVec) =
      bondStateDensity G.bondVec := by
  rw [map_bondStateDensity_eq_leftBondDensity_dualNormalization, hDual, bondStateDensity]

/-- Multi-site Heisenberg observable insertion for raw GVBS data: for a product
observable $A_1 \otimes \cdots \otimes A_n$ this equals
$\mathbb{E}_{A_1} \circ \cdots \circ \mathbb{E}_{A_n}(B)$.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.1) and
(3.5), lines 1403--1446. -/
noncomputable def heisenbergMultiSiteMap (G : GVBSData d k) {n : ℕ}
    (X : Matrix (Cfg d n) (Cfg d n) ℂ) (B : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  ∑ τ : Cfg d n, ∑ σ : Cfg d n,
    X τ σ •
      ((Kraus.evalWord G.heisenbergTensor (List.ofFn τ).reverse)ᴴ * B *
        Kraus.evalWord G.heisenbergTensor (List.ofFn σ).reverse)

/-- Multi-site insertion of the identity observable is the $n$-th power of the
one-site Heisenberg transfer map. -/
theorem heisenbergMultiSiteMap_one (G : GVBSData d k) (n : ℕ)
    (B : Matrix (Fin k) (Fin k) ℂ) :
    G.heisenbergMultiSiteMap (1 : Matrix (Cfg d n) (Cfg d n) ℂ) B =
      (Kraus.adjointMapLM G.heisenbergTensor ^ n) B := by
  induction n generalizing B with
  | zero =>
    simp only [heisenbergMultiSiteMap, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, pow_zero, Module.End.one_apply]
    rw [Fintype.sum_unique]
    simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih]
    simp only [heisenbergMultiSiteMap, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Kraus.adjointMapLM_apply,
      Kraus.adjointMap_apply]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin d))]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hlist : (List.ofFn (Fin.consEquiv (fun _ => Fin d) (s, σ))).reverse =
        (List.ofFn σ).reverse ++ [s] := by
      simp [Fin.consEquiv_apply, List.ofFn_succ]
    rw [hlist, Kraus.evalWord_append]
    simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The raw finite-chain GVBS numerator for an $n$-site observable $X$ padded
by $\ell$ identity sites on the left and $r$ identity sites on the right, with
boundary matrices $P$ and $Q$.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 1, equation (1.1), and
Section 3, equation (3.1), lines 1403--1410. -/
noncomputable def finiteChainNumerator (G : GVBSData d k)
    (P Q : Matrix (Fin k) (Fin k) ℂ) (ℓ r : ℕ) {n : ℕ}
    (X : Matrix (Cfg d n) (Cfg d n) ℂ) : ℂ :=
  bondFunctional G.bondVec
    (P ⊗ₖ ((Kraus.adjointMapLM G.heisenbergTensor ^ ℓ)
      (G.heisenbergMultiSiteMap X ((Kraus.adjointMapLM G.heisenbergTensor ^ r) Q))))

/-- The normalized finite-chain GVBS expectation on a finite interval with
boundary matrices $P$ and $Q$.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 1, equation (1.1), and
Section 3, equation (3.1). -/
noncomputable def finiteChainExpectation (G : GVBSData d k)
    (P Q : Matrix (Fin k) (Fin k) ℂ) (ℓ r : ℕ) {n : ℕ}
    (X : Matrix (Cfg d n) (Cfg d n) ℂ) : ℂ :=
  G.finiteChainNumerator P Q ℓ r X /
    G.finiteChainNumerator P Q ℓ r (1 : Matrix (Cfg d n) (Cfg d n) ℂ)

private theorem evalWord_forwardTensor_eq_transpose_reverse (G : GVBSData d k)
    (w : List (Fin d)) :
    Kraus.evalWord G.forwardTensor w =
      (Kraus.evalWord G.heisenbergTensor w.reverse)ᵀ := by
  induction w with
  | nil => simp [Kraus.evalWord]
  | cons s ws ih =>
    simp only [Kraus.evalWord_cons, List.reverse_cons, Kraus.evalWord_append,
      Kraus.evalWord_nil, Matrix.mul_one, Matrix.transpose_mul, ih, forwardTensor]

/-- Exact forward-order trace identity for the raw finite-chain GVBS numerator:
transposing inside the trace converts reversed Heisenberg words into forward
words of `G.forwardTensor`, with no site reversal. -/
theorem finiteChainNumerator_eq_trace_forward (G : GVBSData d k)
    (P Q : Matrix (Fin k) (Fin k) ℂ) (ℓ r : ℕ) {n : ℕ}
    (X : Matrix (Cfg d n) (Cfg d n) ℂ) :
    let A := (Kraus.mapLM G.heisenbergTensor ^ ℓ) (leftBondDensity G.bondVec P)
    let B := (Kraus.adjointMapLM G.heisenbergTensor ^ r) Q
    G.finiteChainNumerator P Q ℓ r X =
      ∑ τ : Cfg d n, ∑ σ : Cfg d n,
        X τ σ * Matrix.trace
          (Aᵀ * Kraus.evalWord G.forwardTensor (List.ofFn σ) * Bᵀ *
            (Kraus.evalWord G.forwardTensor (List.ofFn τ))ᴴ) := by
  intro A B
  rw [finiteChainNumerator, bondFunctional_kronecker]
  have hpow : ∀ (m : ℕ) (U V : Matrix (Fin k) (Fin k) ℂ),
      Matrix.trace (U * (Kraus.adjointMapLM G.heisenbergTensor ^ m) V) =
        Matrix.trace (((Kraus.mapLM G.heisenbergTensor ^ m) U) * V) := by
    intro m
    induction m with
    | zero => intro U V; rfl
    | succ m ih =>
      intro U V
      rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply,
        Kraus.adjointMapLM_apply, trace_mul_adjointMap_eq_trace_map_mul]
      exact ih (Kraus.map G.heisenbergTensor U) V
  rw [hpow ℓ (leftBondDensity G.bondVec P), heisenbergMultiSiteMap]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← evalWord_forwardTensor_eq_transpose_reverse,
    show ((Kraus.evalWord G.heisenbergTensor (List.ofFn τ).reverse)ᴴ)ᵀ =
        (Kraus.evalWord G.forwardTensor (List.ofFn τ))ᴴ by
      rw [evalWord_forwardTensor_eq_transpose_reverse, ← conjTranspose_transpose_eq]]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]
  rfl

/-- The raw finite-chain GVBS numerator vanishes on any square observable
$Y^* Y$ whose factor annihilates the open-boundary space of `G.forwardTensor`. -/
theorem finiteChainNumerator_conjTranspose_mul_self_eq_zero (G : GVBSData d k)
    (P Q : Matrix (Fin k) (Fin k) ℂ) (ℓ r : ℕ) {n : ℕ}
    (Y : Matrix (Cfg d n) (Cfg d n) ℂ)
    (hY : ((groundSpace G.forwardTensor n).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
      LinearMap.ker (Matrix.toEuclideanLin Y)) :
    G.finiteChainNumerator P Q ℓ r (Yᴴ * Y) = 0 := by
  classical
  have hC : ∀ b : Cfg d n,
      (∑ σ : Cfg d n, Y b σ • Kraus.evalWord G.forwardTensor (List.ofFn σ)) = 0 := by
    intro b
    apply (Matrix.trace_mul_right_eq_zero_iff _).mp
    intro Z
    have h := LinearMap.mem_ker.mp (hY ((range_groundSpaceMapES G.forwardTensor n).le
      ⟨Matrix.frobeniusEquivEuclidean (Fin k) (Fin k) Z, rfl⟩))
    change Matrix.toEuclideanLin Y (groundSpaceMapES G.forwardTensor n
      (Matrix.frobeniusEquivEuclidean (Fin k) (Fin k) Z)) = 0 at h
    rw [groundSpaceMapES_frobeniusEquivEuclidean_apply] at h
    have hb := congrArg (fun v : EuclideanSpace ℂ (Cfg d n) => v b) h
    change (∑ σ : Cfg d n, Y b σ * Matrix.trace
      (Kraus.evalWord G.forwardTensor (List.ofFn σ) * Z)) = 0 at hb
    simpa only [Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul] using hb
  rw [finiteChainNumerator_eq_trace_forward]
  set A := ((Kraus.mapLM G.heisenbergTensor ^ ℓ) (leftBondDensity G.bondVec P))ᵀ
  set B := ((Kraus.adjointMapLM G.heisenbergTensor ^ r) Q)ᵀ
  have hfactor :
      (∑ τ : Cfg d n, ∑ σ : Cfg d n,
        (Yᴴ * Y) τ σ * Matrix.trace
          (A * Kraus.evalWord G.forwardTensor (List.ofFn σ) * B *
            (Kraus.evalWord G.forwardTensor (List.ofFn τ))ᴴ)) =
      ∑ b : Cfg d n, Matrix.trace
        (A * (∑ σ : Cfg d n, Y b σ • Kraus.evalWord G.forwardTensor (List.ofFn σ)) * B *
          (∑ τ : Cfg d n, Y b τ • Kraus.evalWord G.forwardTensor (List.ofFn τ))ᴴ) := by
    have hL :
        (∑ τ : Cfg d n, ∑ σ : Cfg d n,
          (Yᴴ * Y) τ σ * Matrix.trace
            (A * Kraus.evalWord G.forwardTensor (List.ofFn σ) * B *
              (Kraus.evalWord G.forwardTensor (List.ofFn τ))ᴴ)) =
        ∑ τ : Cfg d n, ∑ σ : Cfg d n, ∑ b : Cfg d n,
          star (Y b τ) * Y b σ * Matrix.trace
            (A * Kraus.evalWord G.forwardTensor (List.ofFn σ) * B *
              (Kraus.evalWord G.forwardTensor (List.ofFn τ))ᴴ) := by
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.conjTranspose_apply]
    have hR :
        (∑ b : Cfg d n, Matrix.trace
          (A * (∑ σ : Cfg d n, Y b σ • Kraus.evalWord G.forwardTensor (List.ofFn σ)) * B *
            (∑ τ : Cfg d n, Y b τ • Kraus.evalWord G.forwardTensor (List.ofFn τ))ᴴ)) =
        ∑ b : Cfg d n, ∑ τ : Cfg d n, ∑ σ : Cfg d n,
          star (Y b τ) * Y b σ * Matrix.trace
            (A * Kraus.evalWord G.forwardTensor (List.ofFn σ) * B *
              (Kraus.evalWord G.forwardTensor (List.ofFn τ))ᴴ) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
        Matrix.mul_smul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [hL, hR]
    let e : (Cfg d n × Cfg d n × Cfg d n) ≃ (Cfg d n × Cfg d n × Cfg d n) :=
      { toFun := fun ⟨τ, σ, b⟩ => ⟨b, τ, σ⟩
        invFun := fun ⟨b, τ, σ⟩ => ⟨τ, σ, b⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
      (fun p : Cfg d n × Cfg d n × Cfg d n =>
        star (Y p.2.2 p.1) * Y p.2.2 p.2.1 * Matrix.trace
          (A * Kraus.evalWord G.forwardTensor (List.ofFn p.2.1) * B *
            (Kraus.evalWord G.forwardTensor (List.ofFn p.1))ᴴ))
      (fun q : Cfg d n × Cfg d n × Cfg d n =>
        star (Y q.1 q.2.1) * Y q.1 q.2.2 * Matrix.trace
          (A * Kraus.evalWord G.forwardTensor (List.ofFn q.2.2) * B *
            (Kraus.evalWord G.forwardTensor (List.ofFn q.2.1))ᴴ))
      (fun ⟨_, _, _⟩ => rfl)
  rw [hfactor]
  simp only [hC, mul_zero, zero_mul, Matrix.conjTranspose_zero, Matrix.trace_zero,
    Finset.sum_const_zero]

/-- Every nondegenerate finite-chain GVBS expectation assigns expectation one
to the open-boundary support projection of `G.forwardTensor`. -/
theorem finiteChainExpectation_groundSpaceProjection_eq_one (G : GVBSData d k)
    (P Q : Matrix (Fin k) (Fin k) ℂ) (ℓ r n : ℕ)
    (hden : G.finiteChainNumerator P Q ℓ r (1 : Matrix (Cfg d n) (Cfg d n) ℂ) ≠ 0) :
    G.finiteChainExpectation P Q ℓ r (groundSpaceProjectionMatrix G.forwardTensor n) = 1 := by
  let proj := groundSpaceProjectionMatrix G.forwardTensor n
  have hProj : IsStarProjection proj :=
    isStarProjection_groundSpaceProjectionMatrix G.forwardTensor n
  have hComp : IsStarProjection (1 - proj) := hProj.one_sub
  have hKer : ((groundSpace G.forwardTensor n).map
      (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
      LinearMap.ker (Matrix.toEuclideanLin (1 - proj)) := by
    intro v hv
    change Matrix.toEuclideanCLM (n := Cfg d n) (𝕜 := ℂ) (1 - proj) v = 0
    rw [map_sub, map_one]
    simp only [proj, groundSpaceProjectionMatrix, StarAlgEquiv.apply_symm_apply,
      sub_apply, one_apply_eq_self, Submodule.starProjection_eq_self_iff.mpr hv, sub_self]
  have hZero : G.finiteChainNumerator P Q ℓ r (1 - proj) = 0 := by
    have hsq : (1 - proj)ᴴ * (1 - proj) = 1 - proj := by
      rw [← Matrix.star_eq_conjTranspose, hComp.isSelfAdjoint.star_eq, hComp.isIdempotentElem.eq]
    rw [← hsq]
    exact G.finiteChainNumerator_conjTranspose_mul_self_eq_zero P Q ℓ r (1 - proj) hKer
  have hLin : G.finiteChainNumerator P Q ℓ r (1 - proj) =
      G.finiteChainNumerator P Q ℓ r (1 : Matrix (Cfg d n) (Cfg d n) ℂ) -
        G.finiteChainNumerator P Q ℓ r proj := by
    simp only [finiteChainNumerator, bondFunctional_kronecker, heisenbergMultiSiteMap,
      Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, map_sub, Matrix.mul_sub,
      Matrix.trace_sub]
  have hEq : G.finiteChainNumerator P Q ℓ r proj =
      G.finiteChainNumerator P Q ℓ r (1 : Matrix (Cfg d n) (Cfg d n) ℂ) :=
    (sub_eq_zero.mp (hLin.symm.trans hZero)).symm
  rw [finiteChainExpectation, hEq, div_self hden]

end GVBSData

/-- A translation-invariant quasi-local state obtained as a GVBS boundary limit
of raw data $G = (W, \phi)$ with positive semidefinite boundary matrices
$P_{M,N}, Q_{M,N} \ge 0$ along an exhaustion $M \to -\infty, N \to +\infty$.
No normalization, stationarity, irreducibility, or faithfulness of $G$ is
assumed.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 1, equation (1.1), and
Section 3, equation (3.1), lines 1387--1410. -/
def IsGVBSBoundaryLimit [NeZero d] (G : GVBSData d k)
    (ω : SpinChain.QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ) : Prop :=
  ω ∈ SpinChain.quasiLocalStateSpace (Fin d) ∧
  (∀ (b : ℤ) (X : SpinChain.QuasiLocalAlgebra (Fin d)),
    ω (SpinChain.quasiLocalTranslation (Fin d) b X) = ω X) ∧
  ∃ (ι : Type) (f : Filter ι) (_ : f.NeBot) (M N : ι → ℤ)
    (P Q : ι → Matrix (Fin k) (Fin k) ℂ),
    Tendsto M f atBot ∧ Tendsto N f atTop ∧
    (∀ t, (P t).PosSemidef) ∧ (∀ t, (Q t).PosSemidef) ∧
    ∀ (a : ℤ) (n : ℕ) (X : Matrix (Cfg d n) (Cfg d n) ℂ),
      (∀ᶠ t in f,
        G.finiteChainNumerator (P t) (Q t) (a - M t).toNat (N t - (a + n) + 1).toNat
          (1 : Matrix (Cfg d n) (Cfg d n) ℂ) ≠ 0) ∧
      Tendsto
        (fun t => G.finiteChainExpectation (P t) (Q t)
          (a - M t).toNat (N t - (a + n) + 1).toNat X)
        f (𝓝 (ω (SpinChain.quasiLocalIntervalObservable (Fin d) a n X)))

/-- Every GVBS boundary-limit state is supported in the open-boundary space of
`G.forwardTensor` on every finite interval.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equation (3.1) and
Section 4, lines 1724--1738. -/
theorem IsGVBSBoundaryLimit.groundSpaceProjection_eq_one [NeZero d] {G : GVBSData d k}
    {ω : SpinChain.QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ} (hLim : IsGVBSBoundaryLimit G ω)
    (a : ℤ) (n : ℕ) :
    ω (SpinChain.quasiLocalIntervalObservable (Fin d) a n
      (groundSpaceProjectionMatrix G.forwardTensor n)) = 1 := by
  obtain ⟨_, _, ι, f, hf, M, N, P, Q, _, _, _, _, hConv⟩ := hLim
  obtain ⟨hDen, hTend⟩ := hConv a n (groundSpaceProjectionMatrix G.forwardTensor n)
  have hOne : Tendsto
      (fun t => G.finiteChainExpectation (P t) (Q t)
        (a - M t).toNat (N t - (a + n) + 1).toNat
        (groundSpaceProjectionMatrix G.forwardTensor n))
      f (𝓝 (1 : ℂ)) :=
    tendsto_const_nhds.congr' (hDen.mono fun t ht =>
      (G.finiteChainExpectation_groundSpaceProjection_eq_one (P t) (Q t) _ _ n ht).symm)
  exact tendsto_nhds_unique hTend hOne

/-! ## Exact orientation duality and literal (3.2a)--(3.2b) realization -/

/-- The transposed similarity-dual tensor $K_s = (\rho^{-1/2} A_s \rho^{1/2})^T$
carrying a faithful left-canonical stationary MPS $(A, \rho)$ in the forward
convention to a left-canonical stationary Heisenberg tensor $(K, \rho^T)$ with
identical non-reversed multi-site expectations. -/
noncomputable def heisenbergDualTensor (A : MPSTensor d D)
    (ρ : Matrix (Fin D) (Fin D) ℂ) : MPSTensor d D :=
  fun s => ((CFC.sqrt ρ)⁻¹ * A s * CFC.sqrt ρ)ᵀ

private theorem cfc_sqrt_herm_inv_mul_self [NeZero D] {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosDef) :
    (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ ∧
      (CFC.sqrt ρ)⁻¹ * CFC.sqrt ρ = 1 ∧
      CFC.sqrt ρ * (CFC.sqrt ρ)⁻¹ = 1 ∧
      CFC.sqrt ρ * CFC.sqrt ρ = ρ ∧
      ((CFC.sqrt ρ)⁻¹)ᴴ = (CFC.sqrt ρ)⁻¹ := by
  have hHerm : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := Matrix.conjTranspose_cfc_sqrt ρ
  have hUnit : IsUnit (CFC.sqrt ρ).det := hρ.isUnit_det_cfc_sqrt
  have hInvL : (CFC.sqrt ρ)⁻¹ * CFC.sqrt ρ = 1 := Matrix.nonsing_inv_mul _ hUnit
  have hInvR : CFC.sqrt ρ * (CFC.sqrt ρ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hUnit
  have hSq : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hInvHerm : ((CFC.sqrt ρ)⁻¹)ᴴ = (CFC.sqrt ρ)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hHerm]
  exact ⟨hHerm, hInvL, hInvR, hSq, hInvHerm⟩

/-- The Heisenberg dual of a faithful stationary tensor is left-canonical. -/
theorem isLeftCanonical_heisenbergDualTensor [NeZero D] (A : MPSTensor d D)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hFix : Kraus.map A ρ = ρ) :
    IsLeftCanonical (heisenbergDualTensor A ρ) := by
  obtain ⟨hHerm, hInvL, hInvR, hSq, hInvHerm⟩ := cfc_sqrt_herm_inv_mul_self hρ
  set S := CFC.sqrt ρ
  change (∑ s : Fin d, (heisenbergDualTensor A ρ s)ᴴ * heisenbergDualTensor A ρ s) = 1
  have hterm (s : Fin d) :
      (heisenbergDualTensor A ρ s)ᴴ * heisenbergDualTensor A ρ s =
        (S⁻¹ * (A s * ρ * (A s)ᴴ) * S⁻¹)ᵀ := by
    change ((S⁻¹ * A s * S)ᵀ)ᴴ * (S⁻¹ * A s * S)ᵀ = _
    rw [conjTranspose_transpose_eq, ← Matrix.transpose_mul]
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHerm, hInvHerm]
    calc
      _ = S⁻¹ * (A s * (S * S) * (A s)ᴴ) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (A s * ρ * (A s)ᴴ) * S⁻¹ := by rw [hSq]
  simp_rw [hterm]
  rw [← Matrix.transpose_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  change (S⁻¹ * Kraus.map A ρ * S⁻¹)ᵀ = 1
  rw [hFix, ← hSq]
  calc
    (S⁻¹ * (S * S) * S⁻¹)ᵀ = ((S⁻¹ * S) * (S * S⁻¹))ᵀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hInvL, hInvR, Matrix.one_mul, Matrix.transpose_one]

/-- The transpose $\rho^T$ is stationary for `heisenbergDualTensor A ρ`. -/
theorem map_heisenbergDualTensor_transpose [NeZero D] (A : MPSTensor d D)
    (hA : IsLeftCanonical A) {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) :
    Kraus.map (heisenbergDualTensor A ρ) ρᵀ = ρᵀ := by
  obtain ⟨hHerm, hInvL, hInvR, hSq, hInvHerm⟩ := cfc_sqrt_herm_inv_mul_self hρ
  set S := CFC.sqrt ρ
  rw [Kraus.map_apply]
  have hterm (s : Fin d) :
      heisenbergDualTensor A ρ s * ρᵀ * (heisenbergDualTensor A ρ s)ᴴ =
        (S * ((A s)ᴴ * A s) * S)ᵀ := by
    change (S⁻¹ * A s * S)ᵀ * ρᵀ * ((S⁻¹ * A s * S)ᵀ)ᴴ = _
    rw [conjTranspose_transpose_eq, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHerm, hInvHerm]
    calc
      _ = S * (A s)ᴴ * ((S⁻¹ * S) * (S * S⁻¹)) * A s * S := by
            rw [← hSq]; simp only [Matrix.mul_assoc]
      _ = S * ((A s)ᴴ * A s) * S := by
            rw [hInvL, hInvR, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.transpose_sum, ← Finset.sum_mul, ← Finset.mul_sum, hA, Matrix.mul_one, hSq]

/-- Literal normalized GVBS data $(W', \phi')$ constructed from faithful
left-canonical stationary data $(A, \rho)$ with $\operatorname{Tr}\rho = 1$.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.2a)--(3.2b)
and (3.5), lines 1414--1446. -/
noncomputable def gvbsDataOfFaithfulStationary (A : MPSTensor d D)
    (ρ : Matrix (Fin D) (Fin D) ℂ) : GVBSData d D where
  siteMap := fun p s => ((heisenbergDualTensor A ρ s)ᴴ * (CFC.sqrt ρᵀ)⁻¹) p.1 p.2
  bondVec := fun p => (CFC.sqrt ρᵀ)ᵀ p.1 p.2

/-- The bond state density of `gvbsDataOfFaithfulStationary A ρ` is $\rho^T$. -/
theorem bondStateDensity_gvbsDataOfFaithfulStationary [NeZero D] (A : MPSTensor d D)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) :
    GVBSData.bondStateDensity (gvbsDataOfFaithfulStationary A ρ).bondVec = ρᵀ := by
  have hρT : ρᵀ.PosDef := hρ.transpose
  obtain ⟨hHerm, _, _, hSq, _⟩ := cfc_sqrt_herm_inv_mul_self hρT
  set S := CFC.sqrt ρᵀ
  have hBM : GVBSData.bondMatrix (gvbsDataOfFaithfulStationary A ρ).bondVec = Sᵀ := rfl
  rw [GVBSData.bondStateDensity, GVBSData.leftBondDensity, hBM, Matrix.mul_one,
    conjTranspose_transpose_eq, hHerm, ← Matrix.transpose_mul, Matrix.transpose_transpose, hSq]

/-- The extracted Heisenberg tensor of `gvbsDataOfFaithfulStationary A ρ` is
exactly `heisenbergDualTensor A ρ`. -/
theorem heisenbergTensor_gvbsDataOfFaithfulStationary [NeZero D] (A : MPSTensor d D)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) :
    (gvbsDataOfFaithfulStationary A ρ).heisenbergTensor = heisenbergDualTensor A ρ := by
  have hρT : ρᵀ.PosDef := hρ.transpose
  obtain ⟨_, _, hInvR, _, hInvHerm⟩ := cfc_sqrt_herm_inv_mul_self hρT
  set S := CFC.sqrt ρᵀ
  funext s
  have hBM : GVBSData.bondMatrix (gvbsDataOfFaithfulStationary A ρ).bondVec = Sᵀ := rfl
  have hSl : (gvbsDataOfFaithfulStationary A ρ).siteSlice s =
      (heisenbergDualTensor A ρ s)ᴴ * S⁻¹ := rfl
  rw [GVBSData.heisenbergTensor, hBM, hSl, Matrix.transpose_transpose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hInvHerm,
    ← Matrix.mul_assoc, hInvR, Matrix.one_mul]

private theorem dualNormalizationMatrix_gvbsDataOfFaithfulStationary [NeZero D]
    (A : MPSTensor d D) (hA : IsLeftCanonical A) {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosDef) :
    (gvbsDataOfFaithfulStationary A ρ).dualNormalizationMatrix = 1 := by
  have hρT : ρᵀ.PosDef := hρ.transpose
  obtain ⟨hHermT, hInvLT, hInvRT, hSqT, hInvHermT⟩ := cfc_sqrt_herm_inv_mul_self hρT
  set ST := CFC.sqrt ρᵀ
  let G := gvbsDataOfFaithfulStationary A ρ
  rw [GVBSData.dualNormalizationMatrix_eq_sum]
  have hBM : GVBSData.bondMatrix G.bondVec = STᵀ := rfl
  have hM2 : (GVBSData.bondMatrix G.bondVec)ᴴ * GVBSData.bondMatrix G.bondVec = (ρᵀ)ᵀ := by
    rw [hBM, conjTranspose_transpose_eq, hHermT, ← Matrix.transpose_mul, hSqT]
  have hterm (s : Fin d) :
      (G.siteSlice s)ᵀ * ((GVBSData.bondMatrix G.bondVec)ᴴ * GVBSData.bondMatrix G.bondVec) *
        ((G.siteSlice s)ᵀ)ᴴ =
        (ST⁻¹ * (heisenbergDualTensor A ρ s * ρᵀ * (heisenbergDualTensor A ρ s)ᴴ) * ST⁻¹)ᵀ := by
    have hSl : G.siteSlice s = (heisenbergDualTensor A ρ s)ᴴ * ST⁻¹ := rfl
    rw [hM2, hSl, Matrix.transpose_mul, Matrix.conjTranspose_mul,
      conjTranspose_transpose_eq, conjTranspose_transpose_eq,
      Matrix.conjTranspose_conjTranspose, hInvHermT]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  change (∑ s : Fin d,
    (G.siteSlice s)ᵀ * ((GVBSData.bondMatrix G.bondVec)ᴴ * GVBSData.bondMatrix G.bondVec) *
      ((G.siteSlice s)ᵀ)ᴴ) = 1
  simp_rw [hterm]
  rw [← Matrix.transpose_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  change (ST⁻¹ * Kraus.map (heisenbergDualTensor A ρ) ρᵀ * ST⁻¹)ᵀ = 1
  rw [map_heisenbergDualTensor_transpose A hA hρ, ← hSqT]
  calc
    (ST⁻¹ * (ST * ST) * ST⁻¹)ᵀ = ((ST⁻¹ * ST) * (ST * ST⁻¹))ᵀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hInvLT, hInvRT, Matrix.one_mul, Matrix.transpose_one]

private theorem trace_similarity_cancel {ρ S Sinv X Y : Matrix (Fin D) (Fin D) ℂ}
    (hInvL : Sinv * S = 1) (hInvR : S * Sinv = 1) (hSq : S * S = ρ) :
    Matrix.trace (ρ * (Sinv * X * S) * (S * Y * Sinv)) = Matrix.trace (X * ρ * Y) := by
  calc
    Matrix.trace (ρ * (Sinv * X * S) * (S * Y * Sinv))
        = Matrix.trace (Sinv * (S * S * Sinv * X * (S * S) * Y)) := by
          rw [← hSq, ← Matrix.mul_assoc _ _ Sinv, Matrix.trace_mul_comm _ Sinv]
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (X * ρ * Y) := by
          have h1 : Sinv * (S * S * Sinv * X * (S * S) * Y) =
              (Sinv * S) * (S * Sinv) * X * (S * S) * Y := by simp only [Matrix.mul_assoc]
          rw [h1, hInvL, hInvR, Matrix.one_mul, Matrix.one_mul, hSq]

private theorem finiteChainNumerator_eq_observableInsertionExpectation_of_similarity
    (G : GVBSData d D) (A : MPSTensor d D) (ρ S Sinv : Matrix (Fin D) (Fin D) ℂ)
    (hTr : Matrix.trace ρ = 1) (hHerm : Sᴴ = S) (hInvHerm : Sinvᴴ = Sinv)
    (hInvL : Sinv * S = 1) (hInvR : S * Sinv = 1) (hSq : S * S = ρ)
    (hFwd : G.forwardTensor = fun s => Sinv * A s * S)
    (hKFix : Kraus.mapLM G.heisenbergTensor (GVBSData.bondStateDensity G.bondVec) =
      GVBSData.bondStateDensity G.bondVec)
    (hBond : GVBSData.bondStateDensity G.bondVec = ρᵀ)
    (hAdjFix : Kraus.adjointMapLM G.heisenbergTensor 1 = 1)
    (ℓ r n : ℕ) (X : Matrix (Cfg d n) (Cfg d n) ℂ) :
    G.finiteChainNumerator 1 1 ℓ r X = observableInsertionExpectation A ρ X := by
  rw [G.finiteChainNumerator_eq_trace_forward]
  have hpowL :
      (Kraus.mapLM G.heisenbergTensor ^ ℓ) (GVBSData.leftBondDensity G.bondVec 1) = ρᵀ := by
    change (Kraus.mapLM G.heisenbergTensor ^ ℓ) (GVBSData.bondStateDensity G.bondVec) = ρᵀ
    rw [Module.End.pow_apply, Function.IsFixedPt.iterate hKFix ℓ, hBond]
  have hpowR : (Kraus.adjointMapLM G.heisenbergTensor ^ r) (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    rw [Module.End.pow_apply, Function.IsFixedPt.iterate hAdjFix r]
  have hEval (w : List (Fin d)) :
      Kraus.evalWord G.forwardTensor w = Sinv * Kraus.evalWord A w * S := by
    rw [hFwd]
    induction w with
    | nil => simp only [Kraus.evalWord_nil, Matrix.mul_one, hInvL]
    | cons s ws ih =>
      simp only [Kraus.evalWord_cons, ih]
      calc
        Sinv * A s * S * (Sinv * Kraus.evalWord A ws * S)
            = Sinv * A s * (S * Sinv) * Kraus.evalWord A ws * S := by simp only [Matrix.mul_assoc]
        _ = Sinv * (A s * Kraus.evalWord A ws) * S := by
              rw [hInvR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hpowL, hpowR, Matrix.transpose_transpose, Matrix.transpose_one,
    observableInsertionExpectation, hTr, div_one, physicalObservableTransfer_apply]
  simp_rw [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => congrArg (_ * ·) ?_
  rw [Matrix.mul_one, hEval, hEval, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hHerm, hInvHerm, ← Matrix.mul_assoc S]
  exact trace_similarity_cancel hInvL hInvR hSq

/-- The normalized GVBS realization of faithful stationary generators satisfies
both of Nachtergaele's normalization equations (3.2a) and (3.2b), has unit bond
vector, and reproduces every finite-interval expectation without site reversal
and with redundant boundary limits.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.2a)--(3.2b)
and (3.5), lines 1414--1446. -/
theorem gvbsDataOfFaithfulStationary_normalized_and_expectations [NeZero D]
    (A : MPSTensor d D) (hA : IsLeftCanonical A) {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosDef) (hTr : Matrix.trace ρ = 1) (hFix : Kraus.map A ρ = ρ) :
    let G := gvbsDataOfFaithfulStationary A ρ
    G.heisenbergSiteMap 1 1 = 1 ∧
    G.dualNormalizationMatrix = 1 ∧
    GVBSData.bondFunctional G.bondVec 1 = 1 ∧
    ∀ (ℓ r n : ℕ) (X : Matrix (Cfg d n) (Cfg d n) ℂ),
      G.finiteChainNumerator 1 1 ℓ r X = observableInsertionExpectation A ρ X := by
  intro G
  have hK : G.heisenbergTensor = heisenbergDualTensor A ρ :=
    heisenbergTensor_gvbsDataOfFaithfulStationary A hρ
  have hKTP : IsLeftCanonical G.heisenbergTensor := by
    rw [hK]; exact isLeftCanonical_heisenbergDualTensor A hρ hFix
  have hBond : GVBSData.bondStateDensity G.bondVec = ρᵀ :=
    bondStateDensity_gvbsDataOfFaithfulStationary A hρ
  have hKFix : Kraus.mapLM G.heisenbergTensor (GVBSData.bondStateDensity G.bondVec) =
      GVBSData.bondStateDensity G.bondVec := by
    change Kraus.map G.heisenbergTensor (GVBSData.bondStateDensity G.bondVec) = _
    rw [hK, hBond]
    exact map_heisenbergDualTensor_transpose A hA hρ
  have h32a : G.heisenbergSiteMap 1 1 = 1 :=
    (G.heisenbergSiteMap_one_one_eq_one_iff_isLeftCanonical).mpr hKTP
  have h32b : G.dualNormalizationMatrix = 1 :=
    dualNormalizationMatrix_gvbsDataOfFaithfulStationary A hA hρ
  have hUnit : GVBSData.bondFunctional G.bondVec 1 = 1 := by
    rw [show (1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) = 1 ⊗ₖ 1 from
      (Matrix.one_kronecker_one).symm, GVBSData.bondFunctional_kronecker,
      show GVBSData.leftBondDensity G.bondVec 1 = GVBSData.bondStateDensity G.bondVec from rfl,
      hBond, Matrix.mul_one, Matrix.trace_transpose, hTr]
  have hAdjFix : Kraus.adjointMapLM G.heisenbergTensor 1 = 1 := by
    change Kraus.adjointMap G.heisenbergTensor 1 = 1
    rw [← G.heisenbergSiteMap_one_eq_adjointMap]
    exact h32a
  obtain ⟨hHerm, hInvL, hInvR, hSq, hInvHerm⟩ := cfc_sqrt_herm_inv_mul_self hρ
  have hFwd : G.forwardTensor = fun s => (CFC.sqrt ρ)⁻¹ * A s * CFC.sqrt ρ := by
    funext s
    rw [GVBSData.forwardTensor, hK, heisenbergDualTensor, Matrix.transpose_transpose]
  refine ⟨h32a, h32b, hUnit, fun ℓ r n X =>
    finiteChainNumerator_eq_observableInsertionExpectation_of_similarity G A ρ
      (CFC.sqrt ρ) (CFC.sqrt ρ)⁻¹ hTr hHerm hInvHerm hInvL hInvR hSq hFwd hKFix hBond hAdjFix
      ℓ r n X⟩

end MPSTensor
