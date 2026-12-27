# Two-sided zippers on one site

**Answer to [Inamura, arXiv:2602.12053v3](https://arxiv.org/pdf/2602.12053v3),
§VII, Outlook Question 1, p. 59.** Yes. The two input tensors already satisfy
Definition IV.1. With periodic fusion (V.1) at every positive length, the
same maps satisfy (V.2)–(V.6) on **one site and every longer block**.
All channels work at once, including repeated occurrences. A site can
already be a block chosen to meet the paper's hypotheses.

The reason is short. A site outside a string's range acts by the identity.
To build the zippers we only need its **average** to act by the identity.
For two layers the inner layer passes this average to the outer layer,
whose fixed point absorbs it. This saves an entire site. After averaging,
discard the bond vectors that cannot get through the cut. The remaining
tensor has two positive definite fixed points, so its invariant subspaces
split. The arbitrary-tensor fundamental theorem identifies the summands
from the periodic data.

## What the equations say

Use physical output first and the left bond as the row. Write $A_p=A^{ij}$
for $p=(i,j)$, $A_w$ for the ordered product along a word, and
$W^{ij}=\sum_t A^{it}\otimes B^{tj}$. All spaces are finite dimensional
over $\mathbb C$ and $d\ge1$ is the physical dimension. Suppose

$$
\operatorname{tr} W_w=\sum_{s\in S}\operatorname{tr} C_{s,w}
\qquad (|w|>0).
$$

These are exactly the entries of (V.1). Each $C_s$ is injective with
positive bond dimension. We also prove the result for irreducible nonzero
$C_s$, including tensors of nontrivial period.

The inputs use the four two-site identities (IV.10)–(IV.11) and positive
definite right and left forms $X_A,Y_A$ and $X_B,Y_B$ from (IV.6).
Here is a dictionary for the diagrams. Set

$$
E^A_{ij}(H)=\sum_t A^{it}H(A^{jt})^*,\quad
(A^\#)^{ij}=\overline{A^{ji}},\quad
(A^\flat)^{ij}=(A^{ji})^*.
$$

A star on a matrix is its Hermitian adjoint. $E_w$ denotes composition
in word order. The four tests are $E_p E_q H=\delta_{q_1 q_2}E_p H$,
with $q$ nearest the boundary. Read a left boundary in reverse order.
Write $X_0=X_A\otimes X_B$, $Y_0=Y_A\otimes Y_B$.

| End and physical order | Input test $(E,H)$ for $A$ | Test for $W$ | Compression $M$ for channel $s$ |
|---|---|---|---|
| (IV.11) right, (V.6) right | $E^A,X_A$ | $E^W,X_0$ | $L_s$ |
| (IV.10) right, (V.5) right | $E^{A^\#},\bar X_A$ | $E^{W^\#},\bar X_0$ | $\bar L_s$ |
| (IV.10) left, (V.5) left | $E^{A^\flat},Y_A$ | $E^{W^\flat},Y_0$ | $R_s^*$ |
| (IV.11) left, (V.6) left | $E^{(A^\#)^\flat},\bar Y_A$ | $E^{(W^\#)^\flat},\bar Y_0$ | $R_s^T$ |

Use the same tests for $B$. In the paper's arrows $R_s$ sits at the
black vertex on the right and $L_s$ at the white vertex on the left.
The maps in matrix order obey

$$
\begin{aligned}
L_sR_s&=I,\qquad L_sW_wR_s=C_{s,w}, &&\text{(V.2)}\\
W_u\left(\sum_s R_s L_s\right)W_v&=W_uW_v, &&\text{(V.3)}\\
W_uW_v R_s&=W_u R_s C_{s,v},\qquad
L_s W_u W_v=C_{s,u} L_s W_v. &&\text{(V.4)}
\end{aligned}
$$

For $s\ne t$, $L_sR_t=0$. The first line allows the empty word. The others hold for all nonempty
$u,v$. In each row of the table, (V.5)–(V.6) are the single equation

$$
M E^W_w(H_0) M^*=E^{C_s}_w(H_s), \qquad |w|\ge1,
$$

with the indicated orientations on both tensors. The forms on the
right are positive definite fixed points with transfer eigenvalue $d$.
We choose their scale so each proportionality factor is one. Prescribing
other positive Perron forms only rescales the equations. The same argument
works for the inputs at any common localization length $k$, using $k$
sites in place of one and retaining the all-word reduction.

## Proof in three steps

**1. Average one site.** Write $T_A=d^{-1}\sum_i E^A_{ii}$.
The right fixed point has $T_A X_A=X_A$. Indeed if $T_A X_A=c X_A$,
the two-site equation gives $T_A^2 X_A=T_A X_A$. Here $c\ne0$
because an injective tensor on a nonzero bond has some nonzero letter
and $X_A>0$. The same argument applies to the other forms.

Expand $E^W_p E^W_q(X_0)$. The two physical letters between the layers
are summed. The test for $B$ gives a Kronecker delta on the inner letter
next to $X_B$, so

$$
E^W_p E^W_q(X_0)=E^W_p\big(E^A_q(X_A)\otimes X_B\big).
$$

Taking $q=(i,i)$ and averaging over $i$ gives
$E^W_p(T_W X_0)=E^W_p(X_0)$. Thus $X=T_W X_0$ is stationary and
replacing $X_0$ by $X$ preserves every nonempty string. At the opposite end
$Y=T_{W^\flat}Y_0$ has the same property. Physical adjunction reverses
the order of the layers and conjugates the forms, so the argument covers
all four rows. For range $k$, a prefix of length at least $k$ replaces
$p$. Iterating the invisible average $k$ times gives stationary forms.
Full localization of the product can still cost $2k$.

**2. Keep the part of the bond seen from both sides.** Positivity gives

$$
\mathcal R=\operatorname{im}X=\sum_p\operatorname{im}W_p,\qquad
\mathcal N=\ker Y=\bigcap_p\ker W_p .
$$

For range $k$ take all length-$k$ words in these two formulas. Both
subspaces are invariant by stationarity. On
$H=\mathcal R/(\mathcal R\cap\mathcal N)$ use the metric from $Y$.
Choose representatives $J$ of an orthonormal basis in $\mathcal R$ and put
$P=J^*Y$. Then $PJ=I$ and $JP$ acts on $\mathcal R$ as the identity
modulo $\mathcal N$. Thus $D_w=P W_w J$ represents word multiplication,
and

$$
W_u JP W_v=W_u W_v,\qquad
P W_w X=D_w P X,\qquad Y W_w J=Y J D_w .
$$

The first identity needs $|u|,|v|\ge k$. The last two hold for every word.
The induced forms $PXP^*>0$ and $J^*YJ=I$ are stationary for $D$.
The first is definite because $P$ maps $\mathcal R$ onto $H$.

**3. Split and lift.** The traces of $D$ and $W$ agree on every
nonempty word. For $|w|\ge k$, the difference $W_w JP-W_w$ squares
to zero by the first identity. For shorter words repeat the word.
Power traces agreeing on a tail determine the nonzero eigenvalues with
multiplicity by the Vandermonde identity.

Rescale $D$ by $1/\sqrt d$. With a left identity and a faithful stationary
right form, every invariant subspace has invariant orthogonal complement.
Indeed, in upper triangular block form trace preservation on the first
block and stationarity force the off-diagonal block to vanish. Hence the
word module is semisimple. **Here the arbitrary-tensor fundamental
theorem enters.** The periodic trace identity supplies a flag with the
prescribed factors $C_s$ and possibly one-dimensional zero factors.
Split the flag. There are no zero factors since $\sum_p D_p^* D_p=dI$.
Write $l_s,r_s$ for projection and inclusion in this decomposition.
Put $L_s=l_s P$, $R_s=J r_s$. The three displayed cut identities now give
(V.2)–(V.4), since the neighboring word kills any error in $\mathcal N$
or has image in $\mathcal R$.

Finally $L_sW_wX=C_{s,w}L_sX$. Multiply with its adjoint counterpart
for another word, then sum over contracted physical labels. This gives
the first row of the table with $X_s=L_s X L_s^*>0$. Reflection gives
$Y_s=R_s^*Y R_s>0$ and the other direct equation. Conjugation supplies
the two remaining equations. These same maps work for all lengths.

**Why the quotient matters.** Applying the fundamental theorem directly
to $W$ gives an upper triangular form. Periodic traces cannot see the
off-diagonal entries. Assuming these entries vanish would give the
stronger sitewise zipper (V.7), which can fail even after blocking.

## A local intervention you can calculate by hand

Let $K$ be the normalized qubit Kramers–Wannier matrix with entries
$K_{y,x}=2^{-n/2}(-1)^{\sum_j y_j(x_j+x_{j+1})}$ on a ring.
In $K^* (\bigotimes_j Z^{t_j}) K$, $Z$ is the Pauli matrix and
$t_j\in\{0,1\}$. Put $s_j=x_j'\oplus x_j$ for the output and input
bits at site $j$. Summing the intermediate bit $y_j$ gives

$$
\frac12\sum_{y=0}^1(-1)^{y(s_j+s_{j+1}+t_j)}
=[s_{j+1}=s_j\oplus t_j].
$$

Thus a single $Z$ switches the channel. A ring with one switch has zero
amplitude. Two switches give the sum of a spin flip on the arc between
them and the spin flip on its complement. With no switch this is
$I+\sigma_x^{\otimes n}$. The probe acts entirely on physical qubits.

Here is the bond calculation. Write $h_s=\sum_{i\oplus j=s}|ij\rangle$
and $s=i\oplus j$. The stacked letter at a site carrying $t$ and its
two-dimensional quotient are

$$
W_t^{ij}=|ij\rangle\langle h_{s\oplus t}|,\qquad
C_t^{ij}=|s\rangle\langle s\oplus t|,\qquad
L=\sum_s |s\rangle\langle h_s|,\quad R=L^*/2.
$$

The input tensors are the normalized letters
$K^{ij}_{ab}=2^{-1/2}[a=j](-1)^{i(j+b)}$ and their physical adjoints,
with the sign $(-1)^{tj}$ on the input of the upper layer. Their
fixed forms are identities. For $t=0$, the two coordinates of $C_0$
are the two bond-one channels. The averaged forms for $W_t$ are
$X=I_4$ and $Y=\sum_s |h_s\rangle\langle h_s|$, with
$LXL^*=2I_2$ and $R^*YR=I_2$.

One has $LW_t^{ij}=C_t^{ij}L$. The other difference
$W_t^{ij}R-RC_t^{ij}$ has image in $\ker L$, which every preceding
letter kills. This is the broken zipper. No choice of an injective
$R'$ can give a strict right zipper even after blocking. Two words
beginning with $00$ and $11$ and having the same continuation can have
identical nonzero $C$ product, while the two $W$ products have disjoint
ranges. An intertwiner would send that common output to zero.

Uniform $t=1$ gives an irreducible period-two channel. Its two letters
$|0\rangle\langle1|, |1\rangle\langle0|$ generate the full matrix
algebra, yet every fixed length spans only diagonal or only off-diagonal
matrices. This case uses the irreducible extension of the theorem.
The site-dependent calculation above is direct. The uniform theorem
does not assume that a virtual reduction survives arbitrary local changes.

## Scope and sources

* [Inamura v3](https://arxiv.org/pdf/2602.12053v3), §§IV.A–B, V.A–C and
  VII, asks for both conditions after sufficient blocking. §VI treats
  invertible symmetries, non-anomalous examples and Kramers–Wannier
  tensors. §V.B already explains why (V.7) can fail. Our contribution
  is the simultaneous general construction and bound. The qubit example
  illustrates the distinction. We make no priority claim for the example.
* [Molnár et al. v2](https://arxiv.org/pdf/1706.07329v2), Propositions
  20–21 at unit scale, give a reduction and nilpotent residual for one
  normal target. [Ohyama–Ryu v1](https://arxiv.org/pdf/2405.05325v1),
  Proposition 5, (33), gives a broken zipper beyond its nilpotency length.
  The proof above obtains common maps and all four Gram equations.
* [Bultinck et al. v2](https://arxiv.org/pdf/1511.08090v2), §3.2, (21),
  use strict zippers. [Garre-Rubio, Lootens and Molnár v3](https://arxiv.org/pdf/2203.12563v3),
  Appendix A, (38), starts from (2) with a length-independent map on
  arbitrary virtual insertions. Periodic fusion alone supplies no such map.
  We claim neither arbitrary open-boundary closure nor canonical associators.
* [TNLean #11672](https://github.com/LionSR/TNLean/pull/11672) proves
  homogeneity and weak integrality for a finite fusion ring of nonzero
  irreducible MPOs, fusion and adjoints up to matrix product unitaries,
  and identity unit on every positive length. Under those same hypotheses
  we obtain a common finite zipper length for all pairs. Each target is
  a regular tensor representing the prescribed corrected channel on
  every ring. This does not identify the raw corrected bond space.
  [Wen, Inamura and Schäfer-Nameki v1](https://arxiv.org/pdf/2605.15194v1),
  §2.1 Assumptions 1–5 and Theorem 2.1 (2.20), work with physical defect
  and index assumptions. Our theorem concerns finite-dimensional periodic
  MPOs. It leaves general bounded-spread quantum channels outside its scope.

## Reproduction and status

The Lean entry points are in [TwoSidedZipper.lean](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/TwoSidedZipper.lean)
and [FusionZippers.lean](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/FusionZippers.lean).
`MPOTensor.HasTopologicalEnds` takes (IV.6) with any nonzero eigenvalue
and the four local tests. `MPOTensor.HasTopologicalEnds.fixed` derives
the normalization. `MPOTensor.StationaryCut.exists_split` uses
`MPSTensor.nonempty_multiBlockCompression_iff` and
`MPSTensor.FlagData.exists_multiBlockCompression_remainder_eq_zero`.
`MPOTensor.ZipperPair.fixedEnds` also gives all four localization
conditions on the target with the product's range bound, at most two
for Definition IV.1.

The changed modules pass the package build. All six declarations below
report only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
scripts/lake_build_locked.sh TNLean.MPS.Symmetry.MPOSymmetry.Integrality.FusionZippers
lake env lean --stdin <<'LEAN'
import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.FusionZippers
#print axioms MPOTensor.exists_zippers_of_periodic_fusion
#print axioms MPOTensor.HasFixedEnds.hasZippers_mul
#print axioms MPOTensor.HasLocalizedEnds.exists_zippers
#print axioms MPOTensor.IsZipperEnd.eq_smul
#print axioms MPOTensor.ZipperPair.fixedEnds
#print axioms MPOTensor.IsMPOFusionUpToQCA.exists_zippers
LEAN
```

This independent integer check tests the physical example for all
patterns up to five sites. The example is a calculation outside Lean.

```python
from itertools import product
for n in range(1, 6):
    words = list(product((0, 1), repeat=n))
    for t in words:
        allowed = []
        for s in words:                         # s = input XOR output
            e = [(s[j] ^ s[(j+1)%n] ^ t[j]) for j in range(n)]
            a = sum((-1)**sum(b*c for b,c in zip(y,e)) for y in words)
            assert a == 2**n * int(not any(e))
            if a:
                allowed.append(s)
        assert len(allowed) == (0 if sum(t) % 2 else 2)
```
