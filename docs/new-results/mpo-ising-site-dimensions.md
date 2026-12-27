# When can Ising duality move a whole site?

**A site can carry the periodic Ising fusion rules with arbitrary QCA
corrections exactly when its dimension $d$ is even. If every correction
must translate whole sites, the exact condition is $d=2m^2$.**

| $d$ | Arbitrary QCA | Whole-site shifts | Quick check |
|---:|:---:|:---:|---|
| 2 | yes | yes | One qubit |
| 3 | no | no | No qubit factor |
| 4 | yes | no | $2d=8$ |
| 6 | yes | no | $2d=12$ |
| 8 | yes | yes | $2d=16$ |
| 18 | yes | yes | $2d=36$ |

The choice of a site matters. Grouping $r$ consecutive qubits gives a
$d=2^r$ dimensional site, so a whole-site realization exists exactly for
odd $r$. This concerns existence on the new site. The old duality can
always move a *part* of a grouped site.

## What is being classified?

Fix one translation-invariant complex MPO tensor per label of a finite
fusion ring and one per correction. The labels are admissible, meaning
irreducible on the bond and having some nonzero letter. Corrections are
unitary on all nonempty rings. At every positive length require

$$
O_e=I,\qquad O_a O_b=\sum_{c,j}U_{ab}^{c,j}O_c,\qquad
O_a^\dagger=V_a O_{\bar a},\qquad 1\le j\le N_{ab}^c .
$$

For whole-site shifts all $U,V$ are powers of the translation $T$.
The integers can depend on the channel. For Ising use labels $e,\psi,\sigma$,
all self-dual, with $\psi^2=e$, $\psi\sigma=\sigma\psi=\sigma$ and
$\sigma^2=e+\psi$. This fixes the fusion ring. No associator, defect
Hilbert spaces or classification of local channels is asserted.

## Why does a square appear?

Write $\rho_a=\rho(O_a)$, $\lambda_a=\rho(O_a^\dagger)$ and
$R_a=\rho_a/\lambda_a=\iota_a^2$. Here $\rho$ is the infimum of the
ranks of the open length-$L$ operator divided by $d^L$, in TNLean's
orientation $\rho(T)=1/d$. The periodic theorem of
[#11672](https://github.com/LionSR/TNLean/pull/11672) gives positive
rational densities and, writing $d_a$ for the Frobenius–Perron dimension,

$$
n_a=d_a^2=\rho_a\lambda_a\in\mathbb N,\qquad
R_a R_b=R_c\,\rho(U_{ab}^{c,j})^2 .
$$

The tensor step occurs in `IsMPOFusionUpToQCA.index_mul`.
`MPSTensor.nonempty_multiBlockCompression_iff` extracts each
corrected channel from equality of periodic operators. The rank
argument then gives the equation even when the product has a
nilpotent remainder. We assume no virtual fusion maps. For any label with $e$ in $a^2$,
$R_e=1$ and positivity give $R_a=\rho(U_{aa}^{e,j})$. In particular

$$
n_a=\lambda_a^2\,d^{-s}\qquad (U_{aa}^{e,j}=T^s).
$$

An even $s$ makes $n_a$ a square. An odd $s$ makes $d n_a$ a square.
Indeed an integer that is a rational square is an integer square. For
Ising $n_\sigma=2$, so $2d=k^2$ and $k=2m$. With arbitrary corrections
the surviving necessary condition $2\mid d$ follows from the prime
divisor theorem of #11672.

## The construction

On one qubit use the normalized Kramers–Wannier operator
$D_{xy}=2^{-L/2}(-1)^{\sum_i x_i(y_i+y_{i+1})}$ and the spin flip $F$.
They satisfy $D^2=T^{-1}(I+F)$ and $D^\dagger=TD$. An idle extra
register of any dimension gives all even $d$. The correction translates
only the qubit. That alone fails to translate the full site. For instance
at $d=6$ on two sites, the diagonal entry of $(D\otimes I)^2$ on the
qubit word $00$ and qutrit word $01$ is one. A single whole-site shift
of $I+F$ gives zero there.

For $d=2m^2$ use two extra $m$-level registers. On them take the
permutation matrix $H$ with row $(a,b)$ selecting column $(b,r(a))$,
where $r(a)_i=a_{i+1}$. In these coordinates $T_{xy}=1$ precisely when
$y=r(x)$. The local tensor and its square are

$$
H^{(a,b),(c,f)}=\delta_{bc}|a\rangle\langle f|,\qquad
H^2=T_{m^2}.
$$

Thus $D'=D\otimes H^\dagger$ satisfies
$(D')^2=T_d^{-1}(I+F\otimes I)$ and $(D')^\dagger=T_dD'$.
To keep admissibility, tensor first with the identity
and then use `exists_isAdmissible_mpo_eq_mul_mul` on the unitary
spectator. This step also uses arbitrary-tensor compression. The
representative preserves *all* these periodic matrices. Its bond dimension need not equal the displayed
product bond dimension.

**One physical intervention at $d=8$.** Compare $D_0=D\otimes I$
and $D_1=D'$. They have identical singular values since the spectator
is unitary. Prepare $w=|0^L;1^L,0^L\rangle$. Both diagonal amplitudes
$\langle w|D_i^2|w\rangle$ equal one. Insert the projector $P$ onto zero
on the last register at the first site between the layers. Then

$$
\langle w|D_0 P D_0|w\rangle=1,\qquad
\langle w|D_1 P D_1|w\rangle=0 .
$$

The half translation swaps the two constant spectator words, so the
projector kills the second path. This uses no virtual access. The two
operators already have different matrices on other inputs.

## Several transport directions

Let $v$ list prime exponents, $x_a=v(R_a)$, and $\Lambda$ be an additive
subgroup containing every $v(\rho(U_{ab}^{c,j}))$. Then

$$
x_a+x_b-x_c\in 2\Lambda,\qquad v(n_a)=x_a+2v(\lambda_a).
$$

Modulo $2\Lambda$ the labels form a finite subgroup. Products have
some output, the unit maps to zero, and duals give inverses. Hence
$kx_a\in 2\Lambda$ for some $1\le k\le\#\mathrm{labels}$. If $\Lambda$
is finitely generated, the number of independent square classes of
$n_a$ is at most its rank. Indeed independence modulo two lifts to
integer independence by repeatedly halving the coefficients of a
relation. Multiplication by the positive orders preserves independence
and places the resulting vectors in $\Lambda$.

For whole-site shifts $\Lambda=\mathbb Z v(d)$. Write $d=b^g$ with
$b>1$ primitive, so the entries of $v(b)$ have gcd one. Applying a
Bézout linear functional with value one on $v(b)$ shows $x_a=k_a v(b)$
for an integer $k_a$. Therefore $R_a=b^{k_a}$ and
$\iota_a=b^{k_a/2}$. Every nonintegral $d_a$ has the same squarefree
part in its square as $b$. For a self-dual label the sharper formula
above uses $d$ itself. The case $d=4$ illustrates the difference.

## Scope and sources

* [Inamura v3](https://arxiv.org/pdf/2602.12053v3), §VI.C (VI.41)–(VI.43),
  gives the qubit duality and fusion law, with the opposite translation
  convention. The zipper question in §VII is addressed
  [separately](mpo-two-sided-zippers.md).
* [Wen, Inamura and Schäfer-Nameki v1](https://arxiv.org/pdf/2605.15194v1),
  §2.1 Assumptions 1–5, §2.3 Proposition 2.1 and §2.4 Theorem 2.1 (2.20),
  give the square-class grading and the index formula under their defect
  hypotheses, including homogeneity. Their §3.2.2 constructs the qubit
  example. The necessity calculation here also follows from their index
  formula under those assumptions. We hold fixed the allowed corrections
  and the homogeneous site, including its prime powers.
* [Gross, Nesme, Vogts and Werner v2](https://arxiv.org/pdf/0910.3675v2),
  §7 Theorem 9(1,3), give rationality, composition, tensor products
  and the shift index for invertible QCAs.

The fixed-site classification combines these elementary arithmetic
consequences with a matching construction at every allowed size under the
periodic hypotheses. No priority claim is made for the grading, the
index formula, half translations or the arithmetic observation.

## Reproduction

See [IndexLattice.lean](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/IndexLattice.lean),
[WholeSite.lean](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/WholeSite.lean) and
[IsingSiteDimensions.lean](../../TNLean/MPS/Examples/KramersWannier/IsingSiteDimensions.lean).
`exists_zpow` takes the Bézout identity explicitly. The two classification
theorems characterize existence, with arbitrary bond dimensions,
label tensors and corrections.
The package build and the following Lean checks pass with only
`propext`, `Classical.choice`, and `Quot.sound`.

```sh
scripts/lake_build_locked.sh -- lake build TNLean.MPS.Examples.KramersWannier.IsingSiteDimensions && lake env lean --stdin <<'LEAN'
import TNLean.MPS.Examples.KramersWannier.IsingSiteDimensions
open MPOTensor
#print axioms IsMPOFusionUpToQCA.indexValuation_add
#print axioms IsMPOFusionUpToQCA.indexValuation_saturation
#print axioms IsMPOFusionUpToQCA.squareClass_rank_le
#print axioms IsMPOFusionUpToTranslation.exists_zpow
#print axioms IsMPOFusionUpToTranslation.nonintegral_parity
#print axioms IsMPOFusionUpToTranslation.squareClass_rank_le_one
#print axioms IsMPOFusionUpToTranslation.isSquare_or_mul_isSquare
#print axioms IsMPOFusionUpToTranslation.six_sq_ne_two
#print axioms halfTranslation_mul_self
#print axioms KWExample.exists_isingFusion_wholeSite
#print axioms KWExample.isingFusionUpToTranslation_iff
#print axioms KWExample.isingFusionUpToQCA_iff
example : ∃ (χ : Fin 3 → ℕ) (O : ∀ a, MPOTensor 6 (χ a))
    (χU : ∀ a b c, Fin (IsingTwist.isingFusion a b c) → ℕ)
    (U : ∀ a b c j, MPOTensor 6 (χU a b c j)) (χV : Fin 3 → ℕ)
    (V : ∀ a, MPOTensor 6 (χV a)), IsMPOFusionUpToQCA O IsingTwist.isingFusion 0 id U V :=
  (KWExample.isingFusionUpToQCA_iff 6).mpr (by decide)
example {χ : Fin 3 → ℕ} {O : ∀ a, MPOTensor 6 (χ a)}
    {s : ∀ a b c, Fin (IsingTwist.isingFusion a b c) → ℤ} {r : Fin 3 → ℤ}
    (h : IsMPOFusionUpToTranslation O IsingTwist.isingFusion 0 id s r) : False :=
  h.six_sq_ne_two 2 (by simpa using KWExample.sq_perronFrobeniusDim_ising)
example : ∃ (χ : Fin 3 → ℕ) (O : ∀ a, MPOTensor 8 (χ a))
    (s : ∀ a b c, Fin (IsingTwist.isingFusion a b c) → ℤ) (r : Fin 3 → ℤ),
      IsMPOFusionUpToTranslation O IsingTwist.isingFusion 0 id s r :=
  (KWExample.isingFusionUpToTranslation_iff 8).mpr ⟨2, rfl⟩
LEAN
```

The local insertion and the grouping observation are calculations outside
Lean. This integer check tests the unnormalized kernel, the direction of
translation and the insertion for lengths one to four.

```python
from itertools import product
for L in range(1, 5):
    bits = list(product((0,1), repeat=L))
    T = lambda a: a[1:] + a[:1]
    H = lambda a,b: (b,T(a))
    F = lambda a: tuple(1-x for x in a)
    K = lambda a,b: (-1)**sum(x*(y+z) for x,y,z in zip(a,b,T(b)))
    for a,b in product(bits, repeat=2):
        assert H(*H(a,b)) == (T(a),T(b))
        assert sum(K(a,r)*K(r,b) for r in bits) == 2**L * int(a in (T(b),F(T(b))))
    w = ((1,)*L,(0,)*L)
    P = lambda ab: int(ab[1][0] == 0)
    assert H(*H(*w)) == w and (P(w),P(H(*w))) == (1,0)
```
