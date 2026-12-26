# Simple MPDO fixed points: SAL $\Leftrightarrow$ GSNNCH and the sharp $n \ge 3$ blocking threshold

## 1. Context and scope

In [Cirac--Pérez-García--Schuch--Verstraete (arXiv:1606.00608)](https://arxiv.org/abs/1606.00608),
Theorem 4.9 relates five properties of a simple matrix product density operator
(MPDO) tensor $M$ in block-injective canonical form (biCF) with joint one-site
span across its normal basis tensors: saturation of the area law (SAL) with zero
correlation length (ZCL), the Gibbs form of a nearest-neighbor commuting
Hamiltonian (GSNNCH), and the operational renormalization fixed-point (RFP)
condition after blocking.

Two points in the printed Theorem 4.9 / Appendix C.2 development require
completion or correction:

1. **Proposition C.15 and Theorem 4.9 `(ii) ⇒ (v)` fail at $n = 2$.** The source
   claims channels sending two-site physical closures $\mathcal K_2^M(Y)$ to
   three-site closures $\mathcal K_3^M(Y)$ for every virtual boundary $Y$, and
   concludes that the two-site blocking $M^{[2]}$ is an operational RFP. An
   explicit five-letter simple biCF MPDO tensor with SAL and literal idempotence
   $\mathcal E_M^2 = \mathcal E_M$ exhibits a trace-norm increase
   $\|\mathcal K_3^M(Y)\|_1 - \|\mathcal K_2^M(Y)\|_1 = 1/500 > 0$ on a Hermitian
   boundary $Y$, ruling out any positive trace-preserving map from length $2$ to
   length $3$ or $4$
   ([paper-gap note](../paper-gaps/cpsv16_prop_c15_blocking_channel_false.tex)).
2. **Theorem 4.9 `(ii) ⇔ (iii)`** requires building the pairwise orthogonal
   sector projections and verifying sectorwise SAL directly from global SAL,
   ZCL, and the simple biCF structure, without assuming externally supplied
   projectors or sectorwise SAL.

Both issues are resolved formally in Lean with zero extra axioms. In particular,
the blocking threshold **$n \ge 3$** is both sufficient and sharp.

## 2. Main theorems

### Theorem 1 (Outer form and trace-power channel criterion)

Let $K$ carry a physical-sector factorization with left and right tensors
$l_k, r_k$ and positive semidefinite neighboring operators $\eta_{k,h}$, and let
$T_{k,h} = \operatorname{tr}\eta_{k,h}$ be the neighboring trace matrix. Then in
isometric physical coordinates, every physical slice of the $n$-site blocking
$K^{[n]}$ has the block-diagonal outer form

$$
\bigoplus_{k,h} l_k[\beta] \otimes r_h[\alpha] \otimes N^{(n)}_{k,h},
\qquad N^{(n)}_{k,h} \ge 0,\qquad \operatorname{tr} N^{(n)}_{k,h} = (T^{n-1})_{k,h},
$$

with $N^{(n)}_{k,h}$ independent of the virtual indices $\alpha,\beta$.
Consequently, whenever $T^{m-1} = T^{n-1}$, tracing out $N^{(m)}_{k,h}$ and
preparing $N^{(n)}_{k,h}/\operatorname{tr} N^{(n)}_{k,h}$ on nonzero-trace
blocks (and a fixed faithful state on zero-trace blocks) defines a quantum
channel $\Phi$ such that $\Phi(\mathcal K_m^K(X)) = \mathcal K_n^K(X)$ for every
virtual boundary $X$.

Two immediate regimes follow without constructing separate refinement and
coarse-graining maps:

- **Rank-one trace matrix (Proposition C.7 for all $m,n \ge 2$).** If
  $T_{k,h} = a_k b_h$ with $\sum_k a_k b_k = 1$, then $T^2 = T$, giving channels
  between $\mathcal K_m^K(X)$ and $\mathcal K_n^K(X)$ for all $m,n \ge 2$.
- **Idempotent physical-trace transfer (all $m,n \ge 3$).** Writing the
  physical-trace transfer as $\mathcal E_K = L Q$ and the trace matrix as
  $T = Q L$, idempotence $\mathcal E_K^2 = \mathcal E_K$ forces

  $$
  T^3 = Q (LQ)^2 L = Q (LQ) L = T^2,
  $$

  which stabilizes $T^{n-1} = T^2$ for every $n \ge 3$ (while leaving $T^2 \neq T$
  possible at $n = 2$).

### Theorem 2 (Corrected Proposition C.15 and Theorem 4.9 `(ii) ⇒ (v)` for $n \ge 3$)

Let $M$ be a simple tensor in block-injective canonical form (every basis tensor
has non-nilpotent physical-trace transfer and the basis tensors have joint
one-site span) satisfying saturation of the area law and literal idempotence
$\mathcal E_M^2 = \mathcal E_M$. Then:

1. For every $m, n \ge 3$, there is a quantum channel $\Phi$ such that
   $\Phi(\mathcal K_m^M(Y)) = \mathcal K_n^M(Y)$ for every virtual boundary $Y$.
2. For every block length $n \ge 3$, the blocked tensor $M^{[n]}$ is an
   operational renormalization fixed point (`IsRFPViaTS (M.blockOp n)`).

Combined with the five-letter trace-norm counterexample at $n = 2$, the threshold
$n \ge 3$ is sharp.

### Theorem 3 (Unconditional SAL $\Leftrightarrow$ GSNNCH for simple tensors)

Let $M$ be a simple MPDO tensor in block-injective canonical form with joint
one-site span and source zero correlation length (`IsSourceZCL M`). Then:

$$
\operatorname{IsSAL}(M) \iff \operatorname{HasGSNNCHForm}(M).
$$

Moreover, under SAL and ZCL the copy weights of each basis tensor agree and the
common-weight-absorbed basis tensors admit a length-independent
`OrthogonalCommutingSectorFamily` realizing each basis MPO with exact equality
on every periodic chain of length at least two.

## 3. Formalization map

| Result | Lean declaration | File |
| --- | --- | --- |
| $T^3 = T^2$ from $\mathcal E_K^2 = \mathcal E_K$ | `MPOTensor.PhysicalSectorFactorization.traceMatrix_pow_three` | [`BlockedSectorChannels.lean`](../../TNLean/MPS/MPDO/PhysicalSector/BlockedSectorChannels.lean) |
| General $T^m = T^n$ closure channel | `MPOTensor.PhysicalSectorFactorization.exists_isChannel_physCloseN_of_traceMatrix_pow_eq` | [`BlockedSectorChannels.lean`](../../TNLean/MPS/MPDO/PhysicalSector/BlockedSectorChannels.lean) |
| Proposition C.7 for all $m,n \ge 2$ | `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.exists_isChannel_physCloseN` | [`BlockedSectorChannels.lean`](../../TNLean/MPS/MPDO/PhysicalSector/BlockedSectorChannels.lean) |
| Idempotent-transfer channels for all $m,n \ge 3$ | `MPOTensor.PhysicalSectorFactorization.exists_isChannel_physCloseN_of_physTraceTransfer_sq` | [`BlockedSectorChannels.lean`](../../TNLean/MPS/MPDO/PhysicalSector/BlockedSectorChannels.lean) |
| Corrected Proposition C.15 ($m,n \ge 3$) | `MPOTensor.exists_isChannel_physCloseN_of_isSAL_of_physTraceTransfer_sq` | [`BNTFactorizationChannels.lean`](../../TNLean/MPS/MPDO/BNTSectors/BNTFactorizationChannels.lean) |
| Corrected Theorem 4.9 `(ii) ⇒ (v)` ($n \ge 3$) | `MPOTensor.blockOp_isRFPViaTS_of_isSAL_of_physTraceTransfer_sq` | [`BNTFactorizationChannels.lean`](../../TNLean/MPS/MPDO/BNTSectors/BNTFactorizationChannels.lean) |
| Sharpness counterexample at $n = 2$ | `MPOTensor.CPSVBlockingChannelCounterexample.printed_propositionC15_and_theorem49_ii_to_v_are_false` | [`CPSVBlockingChannelAmbientCounterexample.lean`](../../TNLean/MPS/Examples/NonCartesianSectors/CPSVBlockingChannelAmbientCounterexample.lean) |
| Length-independent commuting sectors from SAL + ZCL | `MPOTensor.exists_orthogonalCommutingSectorFamily_of_isSAL_of_isSourceZCL` | [`BNTSectorCommutingFamily.lean`](../../TNLean/MPS/MPDO/BNTSectors/BNTSectorCommutingFamily.lean) |
| Theorem 4.9 `(ii) ⇒ (iii)` without supplied projectors | `MPOTensor.hasGSNNCHForm_of_isSAL_of_isSourceZCL` | [`BNTSectorCommutingFamily.lean`](../../TNLean/MPS/MPDO/BNTSectors/BNTSectorCommutingFamily.lean) |
| Theorem 4.9 `(ii) ⇔ (iii)` equivalence | `MPOTensor.isSAL_iff_hasGSNNCHForm_of_isSourceZCL` | [`OrthogonalSectorAreaLaw.lean`](../../TNLean/MPS/MPDO/BNTSectors/OrthogonalSectorAreaLaw.lean) |
