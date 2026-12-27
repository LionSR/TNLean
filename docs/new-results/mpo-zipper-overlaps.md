# What two local operators reveal about a virtual cut

**Two local operations tell us how many virtual states can be removed
from a stack of two injective MPOs as a common zero block.** At a zipper
of range one, two- and three-site rings suffice. For complete zipper
families joined without an intervening site, the possible comparison
errors are exactly the matrices of rank at most this number.

## An experiment with two qubits per site

Let $S$ exchange the second qubit of each site with the first qubit of
its right neighbour. Let $T$ shift both qubits one site to the right.
On every nonempty ring,

$$S^2=TT^\dagger=I.$$

Each layer is unitary and injective with bond dimension four. Even the
one-site transfer maps coincide, $X\mapsto\operatorname{tr}(X)I$.
One operation between the layers already distinguishes the circuits.
On three sites read the diagonal element in $|00,10,00\rangle$.
Insert $Z$ on the first qubit of site zero. For $SZS$ it reads site two's
second bit and gives $+1$. For $TZT^\dagger$ it reads site one's first
bit and gives $-1$.

| Physical measurement | $T,T^\dagger$ | $S,S$ |
|---|---:|---:|
| Rank of two-site table | 256 | 256 |
| Rank after the three-site zero tests | 0 | 144 |
| Removable virtual states | 0 | 9 |
| Overlap between two lifts of one identity channel | $1$ | any complex number |

The last line fixes both maps wherever they touch a physical site.
The test measures their remaining freedom without choosing either map.

## The physical test

Let $A,B$ be separately one-site injective MPOs with common site dimension
$d>0$. Write $D>0$ for the product of their bond dimensions. Mark two
neighbouring sites on the ring, ordered as first mark, $k$ ordinary sites,
last mark. A mark $p=((i,a),(b,j))$ fixes the external output $i$ and
input $j$ and inserts $|a\rangle\langle b|$ between the layers. Sum
the middle wires at ordinary sites. Their external pairs form a word
$w$. For marks $p,q$ record the complex matrix element $T_w(p,q)$,
keeping its phase. Hermitian windows suffice by linearity since
$2E_{ab}=(E_{ab}+E_{ba})+i[-i(E_{ab}-E_{ba})]$.

1. Form $C=T_\emptyset$ on the two-site ring. Then $D=\sqrt{\operatorname{rank}C}$.
2. Put a basis of common left kernels of the length-$k$ tables in the
   rows of $X$. Put a basis of common right kernels in the columns of $Y$.
3. The **cut defect** is $\delta_k=\operatorname{rank}(XCY)/D$.
   For the one-site zipper use $k=1$.

**Why this works.** The ordinary letter is $W^{ij}=\sum_a A^{ia}\otimes B^{aj}$.
A mark replaces it by $P_p=A^{ia}\otimes B^{bj}$. These span $M_D$.
Thus $T_w(p,q)=\operatorname{tr}(P_p W_w P_q)$, and nondegeneracy of
trace gives the first rank. The two kernel tests select exactly the
matrices $M,N$ with $MW_w=W_wN=0$ for all $|w|=k$. Put

$$
\mathcal R=\sum_{|w|=k}\operatorname{im} W_w,\qquad
\mathcal K=\bigcap_{|w|=k}\ker W_w,\qquad
\delta_k=\dim\bigl(\mathcal K/(\mathcal K\cap\mathcal R)\bigr).
$$

A row of $M$ annihilates $\mathcal R$. A column of $N$ lies in
$\mathcal K$. Evaluation between them has rank $\delta_k$.
The trace $\operatorname{tr}(MN)$ sums $D$ independent copies of
this pairing. Redundant marks contribute only null directions.
The test uses no fusion or fixed-point assumption. Basis changes,
complex conjugation and reversing the ring preserve the ranks.
Reversal interchanges the two kernel tests.

**What $\delta_k$ counts.** It is the largest common zero block after
blocking $k$ sites. A removable subspace must lie in $\mathcal K$ and
miss $\mathcal R$. Conversely, choose a complement of
$\mathcal K\cap\mathcal R$ in $\mathcal K$ and project onto it along
a space containing $\mathcal R$. The resulting idempotent $J$ satisfies
$J W_w=W_w J=0$ for every $|w|\ge k$. This is a simultaneous change of
basis. The projection need not be orthogonal.

## With one spectator, comparisons compose

Suppose $W$ has complete families of fusion maps $L_i$ and
splitting maps $R_i$ at range $k$. Each occurrence $i$ has a target
$C_i$ with faithful left and right transfer forms of eigenvalue $d$.
We use the all-word reductions $L_i W_w R_i=C_{i,w}$, including
$L_iR_i=I$, and the broken zipper equations

$$
L_i W_v W_u=C_{i,v}L_i W_u,\qquad
W_u W_v R_i=W_u R_i C_{i,v}\qquad (|u|\ge k).
$$

Completeness says $W_u(\sum_i R_i L_i)W_{u'}=W_uW_{u'}$ when both
outside words have length at least $k$. A lift preserves $L_iW_u$,
$W_uR_i$ for these lengths, both transported forms, all the zipper
identities and within-family biorthogonality.

**Theorem.** For families $P,Q$ there is a unique block matrix
$H(P,Q)$ such that

$$
L^P_i W_u R^Q_j=C^P_{i,u} H_{ij}= H_{ij} C^Q_{j,u}\qquad(|u|\ge k).
$$

It intertwines individual letters, and $H(P,Q)H(Q,S)=H(P,S)$,
$H(P,P)=I$. It changes both families of supported maps, for example
$L^P_i W_u=\sum_j H_{ij} L^Q_j W_u$. For pairwise gauge-inequivalent
normal sectors, Schur's lemma leaves precisely a change of basis on
each multiplicity space.

Over two independently chosen lifts, the possible **bare** matrices
$(L^{P'}_i R^{Q'}_j)_{ij}$ are exactly

$$H(P,Q)+E,\qquad \operatorname{rank} E\le\delta_k.$$

The maximum rank is $\min(\delta_k,\sum_i\dim V_i)$ for the target bonds
$V_i$. If positive, two lifts of one family can even have singular
bare comparison.

### Proof on a smaller bond

At length $k$, $\sum C_u^* Y C_u=d^kY$ and
$\sum C_u X C_u^*=d^k X$ with $X,Y>0$.
Thus $\sum a_u C_u=\sum C_u b_u=I$ for
$a_u=d^{-k}Y^{-1}C_u^*Y$ and $b_u=d^{-k}X C_u^*X^{-1}$.
Set

$$
L^\circ=\sum a_u L W_u,\qquad R^\circ=\sum W_u R b_u.
$$

The broken equations give $L^\circ W_v=L W_v$ and
$W_vR^\circ=W_vR$ for $|v|\ge k$. Also $L^\circ$ kills $\mathcal K$
and $R^\circ$ lands in $\mathcal R$. On the smaller bond
$\mathcal R/(\mathcal R\cap\mathcal K)$ these maps are ordinary
intertwiners, since the broken equations hold on the images and modulo
the common kernel. Thus $H_{ij}=L_i^\circ R_j^\circ$ has both required
identities. The left resolution gives uniqueness from $|u|=k$.
Completeness inserts the identity on the smaller bond, proving composition
and both expansions. The self-comparison is idempotent with identity
diagonal blocks. Its complement has trace zero, so vanishes.

For the exposed cut the error factors as
$(L-L^\circ)(R-R^\circ)$ after stacking the rows and columns. These
differences annihilate $\mathcal R$ and land in $\mathcal K$ respectively.
Thus the product factors through the removable block. Conversely,
factor a desired error through this block as $MN$, extending $M$ by
zero on the complement. In one family take $(L^\circ+M,R^\circ)$.
In the other take $(L^\circ,R^\circ+N)$. The extra terms disappear
against the opposite restricted map even with an empty word.
All four Gram equations survive because they use only supported
contractions and their adjoints. This realizes the entire rank bound.

## Why the two circuits differ

Write $\Omega=|00\rangle+|11\rangle$ for a pair of qubits. For $S$,
the letter with output $(i,k)$ and input $(j,l)$ is $|ij\rangle\langle lk|$.
Stack two copies and regroup the four bond qubits as $(1,4),(2,3)$.
The letter becomes

$$|ij\rangle\langle\Omega|\otimes|\Omega\rangle\langle kl|.$$

The removable block is $\Omega^\perp\otimes\Omega^\perp$, of dimension
$3^2$. For a hand check take $y=(\Omega\otimes\Omega)/2$ and
$u=|01\rangle\otimes|01\rangle$. Writing $W$ for that letter gives
$y^* W=\delta_{ij}\,\langle\Omega|\otimes\langle kl|$ and
$W y=\delta_{kl}|ij\rangle\otimes|\Omega\rangle$.
Thus $y^*Wy=\delta_{ij}\delta_{kl}$ and each end Gram sum gives
the fixed form $4$ for the identity channel. The pairs
$(y^*-u^*,y)$ and $(y^*,y+u)$ have bare cross product zero.
Each supported contraction agrees with $(y^*,y)$.
For the shifts the letters are $|i,j\rangle\sum_a\langle a,a|$ with
$i,j,a$ four-state labels. Their images span the entire bond.

**A failed shortcut.** All $15$ directions in the shifts' kernel are
reachable. None can be deleted. Still $(W^{ii})^n=W^{ii}$ for $n\ge1$.
A strict right zipper after blocking would land in every line spanned
by $|i,i\rangle$, so would be zero.

## How many marks are enough?

The same measurements answer a different question. What if the marks
are far apart? Choose any matrix $G$ satisfying $CGC=C$ by row
reduction. With the same order of indices as before,

$$
T_{uv}=T_u G T_v,\qquad
\operatorname{tr}(P_p W_u P_q W_v)=(T_u G T_v^{\mathsf T})_{pq}.
$$

Thus the two- and three-site data predict every pair of interventions
on two distinct sites, for every distance and every ring size.
The transpose is ordinary, even for complex amplitudes. To see both rules, expand arbitrary matrices $M,N$
in the spanning marks. By $CGC=C$ the row
$(\operatorname{tr} M P_i)_i$ paired through $G$ with the column
$(\operatorname{tr}P_j N)_j$ gives $\operatorname{tr}MN$.
Use $M=P_p W_u$ and either $N=W_vP_q$ or $N=P_qW_v$.

**When two marks already suffice for everything.** Sort the three-site
table by layer. Put the two upper marks and the ordinary site's output
on the row, and the two lower marks and its input on the column. If
this matrix has rank $d$, the two-mark data already determine every
$A_n H B_n$. Inamura's two-site tests guarantee this rank. The swaps
and shifts both give four. The three-state counterexample below gives
one. Appendix C proves the criterion.

**A third mark can carry new information.** On a three-state site
take $B=|0\rangle\langle0|$ of bond one. For the upper layer take
$A^{00}=I_2$ and $A^{01},A^{11},A^{21}=E_{01},E_{10},E_{00}$
with other letters zero. Compare with transposing each bond matrix.
Both layers are injective. The unmarked stack has only one nonzero
letter, $I_2$ at $00$. With at most two marks the order of the matrices
inside the trace is immaterial.
On three sites insert $E_{10}+E_{01}$ at each site. From input $000$
to output $012$ the two values are $1$ and $0$. The matrices are real.
Reflecting the ring exchanges the two upper layers, so this test uses
ordered sites. This is an example for injective layers, without a claim
that they satisfy Inamura's four end tests.

**Three suffice for arbitrary interventions.** Fully mark the two-
and three-site rings. With one physical matrix unit between the layers
at every site, the table in the upper/lower partition is the outer
product of the two layers' periodic vectors. If two pairs of injective
positive-bond layers give identical tables, their individual vectors
agree up to reciprocal factors $c_n,c_n^{-1}$ at $n=2,3$. Indeed both
vectors are nonzero by injectivity. Apply TNLean's existing
[finite-ring reconstruction](../../TNLean/MPS/Symmetry/PeriodicRay/FiniteRingReconstruction.lean)
separately. The two upper tensors differ by a bond gauge and
$c_3/c_2$ on every letter. The lower tensors have their own bond gauge
and the inverse scalar. Hence the two data sets agree exactly when
$A_n H B_n=A_n' H B_n'$ on every nonempty ring for every physical
operator $H$, writing $A_n,B_n$ for the physical layer operators. The converse follows by taking matrix units for $H$.
This reduction to ordinary injective reconstruction is independent
of the zipper theorem.

## Source correspondence and interpretation

**Two different splits.** Along the chain the coefficient
$f_{ab}(w)=(W_w)_{ab}$ satisfies
$f_{ab}(uv)=\sum_c f_{ac}(u)f_{cb}(v)$. This coalgebra is dual to word
multiplication. Across layers the matrix-coefficient coproduct is
$e_{ij}\mapsto\sum_a e_{ia}\otimes e_{aj}$. A mark replaces that sum
by $e_{ia}\otimes e_{bj}$, allowing different middle labels.
This information is missing from the unmarked product.

- [Inamura, arXiv:2602.12053v3](https://arxiv.org/pdf/2602.12053v3),
  §§IV–V, Definitions V.1–V.3, and §VII, Outlook Question 1.
  [TNLean #11683](mpo-two-sided-zippers.md) supplies the complete
  families at $k=1$ from (IV.6), (IV.10)–(IV.11), and (V.1) on
  **all** positive lengths with injective nonzero targets. That is
  where the noncanonical fundamental theorem enters. It splits the
  faithful quotient. A fusion table alone does not specify a
  between-layer intervention or even the underlying bond space.
- [Bultinck et al. v2](https://arxiv.org/pdf/1511.08090v2), §3.2,
  (18)–(21), prove multiplicity-gauge uniqueness when the blocks above
  the diagonal vanish. [Ohyama–Ryu v1](https://arxiv.org/pdf/2405.05325v1),
  Proposition 5, (33), obtain a broken zipper beyond the nilpotency
  length. [Garre-Rubio, Lootens and Molnár v3](https://arxiv.org/pdf/2203.12563v3),
  Appendix A, (2) and (38), use a fixed map on arbitrary virtual
  insertions.
- A single spectator block handles multiplicities. Boundary closure and
  a pentagon for composite trees are separate questions. The rank test
  alone uses standard trace duality. No priority claim is intended.

## Appendix A. Reproduce the checks

The Lean results below use [the zipper definition](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/TwoSidedZipper.lean).
From that directory, [ZipperOverlap](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/ZipperOverlap.lean)
and [ZipperLift](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/ZipperLift.lean) prove the
comparison and lift rules. [CutDefect](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/CutDefect.lean)
proves the exact rank criterion. [ProbeRank](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/ProbeRank.lean)
and [Intervention](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/Intervention.lean)
express restricted rank at least $n$ by the equivalent condition that
one can choose rows and columns in the two kernels with $XCY=I_n$.
[SwapZipper](../../TNLean/MPS/Examples/Shift/SwapZipper.lean) checks
the two products, the one-site probe, zero versus positive defect and
arbitrary scalar overlap for the swap. `separatedTable_eq_iff` in
[Intervention](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/Intervention.lean)
handles all distances. [ThreeMarks](../../TNLean/MPS/Examples/ThreeMarks.lean)
and [MarkedLayers](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/MarkedLayers.lean)
check the third-site example and reconstruction respectively.
[FullSupport](../../TNLean/MPS/Symmetry/MPOSymmetry/Integrality/FullSupport.lean)
proves the two-mark result and rank test in Appendix C.

The package build and the following example passed. The 31 declarations
report only `propext`, `Classical.choice`, `Quot.sound`.

```sh
scripts/lake_build_locked.sh -- lake build TNLean.MPS.Examples.Shift.SwapZipper \
  TNLean.MPS.Examples.ThreeMarks TNLean.MPS.Symmetry.MPOSymmetry.Integrality.FullSupport &&
lake env lean --stdin <<'LEAN'
import TNLean.MPS.Examples.Shift.SwapZipper
import TNLean.MPS.Examples.ThreeMarks
import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.FullSupport
open MPOTensor
#print axioms ZipperPair.overlap_unique
#print axioms ZipperPair.left_change
#print axioms ZipperPair.right_change
#print axioms ZipperPair.overlap_zero_of_separated
#print axioms ZipperPair.overlap_scalar
#print axioms ZipperPair.comparison_inverse
#print axioms ZipperPair.exists_relift_iff_rank_le
#print axioms ZipperPair.exists_singular_iff
#print axioms le_cutDefect_iff_zero_block
#print axioms rank_interventionTable_nil
#print axioms hasProbeRank_interventionTable_iff
#print axioms exists_relift_iff_hasProbeRank
#print axioms RegisterSwap.topological
#print axioms RegisterSwap.arbitrary_overlap
#print axioms RegisterSwap.same_product
#print axioms RegisterSwap.one_site_probe
#print axioms RegisterSwap.detectable
#print axioms exists_inner_inverse
#print axioms intervention_append
#print axioms separated_eq
#print axioms separatedTable_eq_iff
#print axioms gauges_of_full_tables
#print axioms full_tables_iff_all_insertions
#print axioms HasTopologicalEnds.full_support
#print axioms layerPartition_rank_iff
#print axioms two_marks_iff_all_insertions
#print axioms ThreeMarks.injective
#print axioms ThreeMarks.same_stack
#print axioms ThreeMarks.hermitian
#print axioms ThreeMarks.two_marks
#print axioms ThreeMarks.three_marks
example :
    let S := RegisterSwap.tensor (m := 2) finProdFinEquiv finProdFinEquiv
    HasProbeRank (interventionTable S S) 1 1 ∧
      ¬ HasProbeRank (interventionTable (rightShiftTensor 4) (leftShiftTensor 4)) 1 1 :=
  RegisterSwap.detectable finProdFinEquiv finProdFinEquiv
    (show (0 : Fin 2) ≠ 1 by decide)
LEAN
```

## Appendix B. Independent exact check

The explicit vectors $y,u$, strict-zipper check, numerical ranks and Hermitian decomposition
are calculations outside Lean. This script uses only permutations of
physical configurations. It computes both tables for both circuits with
exact arithmetic in SymPy 1.14. The nullspace method returns row bases.

```python
from itertools import product
from sympy import MutableSparseMatrix as Mat

# For A a permutation MPO and B=A†, the two middle rows must agree off the marks.
def shift(x): return x[1:] + x[:1]
def swap(x):
    return tuple(2*(x[i-1]%2)+x[(i+1)%len(x)]//2 for i in range(len(x)))

def tables(f, n):
    T = [Mat(256,256,{}) for _ in range(16 if n==3 else 1)]
    for x,y in product(product(range(4), repeat=n), repeat=2):
        a,b = f(x), f(y)
        if a[1:-1] != b[1:-1]: continue
        def mark(i): return 64*x[i]+16*a[i]+4*b[i]+y[i]
        T[4*x[1]+y[1] if n==3 else 0][mark(0), mark(-1)] += 1
    return [M.to_DM() for M in T]

for f, expected in [(shift, 0), (swap, 144)]:
    x = (0, 2, 0)  # 00, 10, 00
    assert (-1)**(f(x)[0]//2) == (-1 if f==shift else 1)
    C, = tables(f,2)
    S = tables(f,3)
    L = S[0].hstack(*S[1:]).transpose().nullspace()
    R = S[0].vstack(*S[1:]).nullspace()
    assert C.rank() == 256
    assert (L*C*R.transpose()).rank() == expected
    # Group the two upper pairs and unmarked output against the lower data.
    F = Mat(1024,1024,{})
    for ij, M in enumerate(S):
        for (p,q), z in M.to_Matrix().todok().items():
            F[64*(p//16)+4*(q//16)+ij//4, 64*(p%16)+4*(q%16)+ij%4] = z
    assert F.to_DM().rank() == 4
```


## Appendix C. Why two marks suffice for topological inputs

Use the upper and lower letters $A^{ia},B^{aj}$. Let $p,q,r,s$ be
physical pairs. The remaining ordinary site sits after the two marks
in cyclic order. Its middle wire has $d$ possible values. The layer
partition of the three-site table therefore factors as $UV^{\mathsf T}$
where

$$
U_{(p,q,i),a}=\operatorname{tr}(A_p A_q A^{ia}),\qquad
V_{(r,s,j),a}=\operatorname{tr}(B_r B_s B^{aj}).
$$

Since the products $A_p A_q$ span every matrix, a linear relation
among columns of $U$ is exactly a relation among the columns
$(A^{ia})_i$ indexed by $a$. The same holds for the rows $(B^{aj})_j$
and $V$. The partition has rank $d$ exactly when both middle legs have
full support in this sense.

**Why the end tests work.** If $\sum_b c_b B^{bj}=0$ for all $j$,
then $\sum_b c_b E^B_{ba}(X)=0$ for every $a$, in the notation of
[the zipper proof](mpo-two-sided-zippers.md). Apply $E^B_{ii}$ and
sum over $i$. The end test and fixed point give $c_a d X=0$.
Thus every $c_a=0$. Apply this to the reflected adjoint for the upper leg.

**Why the rank suffices.** Consider another realization $A',B'$.
Suppose its two-mark measurements agree at lengths two and three.
Full column rank in both factorizations forces $U,U'$ to have the
same column space, and similarly for $V,V'$. Thus every linear relation
on the products $A_p A_q$ also holds on $A'_p A'_q$. Indeed testing
the relation by every $A^{ia}$ detects it by trace duality, and
these tests are precisely the columns of $U$ with $i$ fixed.

Write $A(x)=\sum_p x_p A_p$. Choose $u$ with $A(u)=I$.
Transport the relations $A(u) A_p=A_p A(u)$ to see that $A'(u)=aI$
for some scalar $a$. Whenever $A_p A_q=A(x)$, transport the relation
$A_p A_q=A(u) A(x)$ to get $A'_p A'_q=a A'(x)$.
The lower layer gives a scalar $b$ by the same argument. Expand
the first two letters on each layer this way, leaving the third
unchanged. By the fully marked length-two equality the fully marked
length-three responses differ only by the factor $ab$. Summing over
one middle wire recovers the common nonzero rank-$d$ table, so $ab=1$.
Now apply fully marked reconstruction.

This argument needs no inverse for either physical operator. Rank below
$d$ indicates a missing direction. It does not by itself prove ambiguity.
