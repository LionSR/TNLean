# Singlet columns with a full gap and a closing regional gap

A particle in a vertical column can hop across a hole, but two particles
cannot pass each other. Their ordered colours survive as a record. In a
zero-energy wave function, moving a particle one rung down doubles its
amplitude. This fixes the wave function within a record up to scale.
A contact at either end can change the record by only a few letters.

There are two results for a region of height $R$ with $R^2$ columns.

* **General boundary terms.** The entanglement entropy is $O(R^2)$ for
  the regional interactions below and arbitrary bounded local contacts on
  the six faces, assuming a unique uniformly gapped full ground state
  annihilated by the regional terms. The exterior can be arbitrarily large.
  [The finite inequality](../../TNLean/PEPS/Examples/BellColumns/AreaLaw.lean)
  includes the dependence on the support, strength and gap.
* **Explicit example.** A connected choice of local interactions has a
  unique frustration-free ground state, gap at least one and entropy exactly
  $R^2\log 2$. The terms do not all commute. After removing the contacts,
  the gap is at most $1/R$, there are at least $2^{R^3}$ independent
  ground states and none is a nonzero product over the physical sites.

This is a simplified application of the [word estimate](word-record-area-law.md).
Here the horizontal rungs are fixed and their antisymmetric colours move.
There are no moving marked bonds, inverse colours, or parity qubits.
The moving-domino construction in §§6–7 of that note remains analytic.
The general three-dimensional frustration-free area-law problem remains open.

## 1. The regional interactions

Write $R=n+1\ge1$. The column index set $I$ is finite. At each $(i,k)$
with $i\in I$ and $1\le k\le R$ put two qutrits on distinct sites of a
horizontal rung. Use the orthonormal pair basis $U$ with columns

$$
 U|a,b\rangle =
 \begin{cases}
 (|a,b\rangle-|b,a\rangle)/\sqrt2 & a<b,\\
 (|a,b\rangle+|b,a\rangle)/\sqrt2 & a>b,\\
 |a,a\rangle & a=b .
 \end{cases}
$$

Only increasing labels are allowed. The hole $o=(0,1)$ and the two
colours $(0,2),(1,2)$ are all maximally entangled on their two levels.
An on-rung projection $G$ penalizes the other six labels. A vertical
link on two neighbouring rungs, lower first, is

$$
 T=\sum_{c\ne o}(2|o,c\rangle-|c,o\rangle)
                    (2\langle o,c|-\langle c,o|).
$$

Here $c$ ranges over all eight other labels. Each block has eigenvalues
$0,5$. Including disallowed labels in the swaps makes the definition
uniform. The swaps preserve the legal subspace. The sum of guards and
links on the $R$ complete levels is $H_{\rm col}$. Along a lateral face
put a qubit $s_k$ at each height with
$$
 H_s=|1\rangle\langle1|_{s_1}+\sum_{k=1}^{R-1}(I-\operatorname{Swap}_{s_k,s_{k+1}}).
$$

Finally include one extra free qutrit $a_i$ per column at the bottom face.
In §4 it is the inside half of a rung split by the cut. The regional
operator is $H_A=H_{\rm col}+H_s$ with identity factors understood.
All terms are positive. The pair basis for complete rungs is internal to
the region, so it does not change the entanglement across the cut.

For a cubic geometry take $I=[R]^2$ and place the two qutrits at fixed
distinct offsets in each cell. The extra sites fit within a bounded
thickness of the corresponding faces. In §4 one may place the two halves
of each split rung immediately above and below the bottom face and the
two qubits at each height on opposite sides of a lateral face. Each term
acts on at most four sites with bounded diameter. The cell coordinates
describe the embedding. The finite matrices use site indices and pairs,
without a separate theorem about Euclidean coordinates.

## 2. The regional kernel and the low-energy test

Every completely filled board of the two allowed colours is killed by
the column terms. Tensor these $2^{|I|R}$ basis states with the empty
side chain and fixed bottom labels. This already gives the dimension
lower bound. On the other hand, every regional zero vector is
antisymmetric on every complete rung. If the amplitudes on one such
rung factor as $f(a)g(b)$ at fixed values of all remaining registers,
they vanish. Indeed, the diagonal products are zero and antisymmetry
would force both $f(a)g(b)$ and $f(b)g(a)$ to be nonzero if either were
nonzero. This excludes products over individual physical sites when
$I\ne\varnothing$. Products over whole rungs **do** occur.

Every side zero vector is invariant under adjacent exchanges and
vanishes on configurations with the first spin occupied. Any occupied
spin can be exchanged to the first position. Thus the side kernel is the
all-zero line. By positivity, every slice of a regional zero vector at
fixed board and bottom labels lies on this line. Take the sum of the $R$
one-excitation vectors on the side, with the board empty and bottom
labels fixed. It is orthogonal to the **entire** kernel, has squared norm
$R$ and energy one. This proves the regional gap bound by the variational
principle. The slow excitation here lives on the lateral chain.

## 3. General contacts

Allow an arbitrary finite exterior $Y$. In the above basis let
$$
 H=H_A\otimes I+I\otimes B+\sum_{j\in J} A_j .
$$
Assume that $H$ is Hermitian with normalized unique ground vector
$\Omega$ up to phase and gap $\Delta>0$, and
$(H_A\otimes I)\Omega=0$. Positive frustration-free extensions with
common energy zero satisfy the last equation.

Let $S\subseteq I$ be a side strip. On each retained column $i\notin S$
fix an end depth $r_{ij}\ge0$ for each contact. A nonzero entry of $A_j$
must leave rung labels unchanged at all heights $r_{ij}<k\le R-r_{ij}$.
A local operator supported away from those rungs has this property even
when expressed in the pair basis. Take $r_{ij}=0$ on untouched columns.
There is no restriction on the action within $S$, on the extra spins
or on the exterior. Put
$$
 F=9^{R|S|}2^R3^{|I|},\qquad
 C=\sum_j\|A_j\|\sum_{i\notin S}4r_{ij}\,38^{4r_{ij}}.
$$
Then, in nats,
$$
 S(\rho_A)\ \le\ \log F + |I\setminus S|\log 2+
        \frac{9\log 76}{2\Delta}\, C . \tag{1}
$$

In particular, for a fixed thickness $d$, discard the side columns within
$d$ layers of any of the four vertical faces. Their number is at most
$4dR$. Suppose $\sum_j\|A_j\|\le K R^2$ and each contact touches at most
$b$ retained columns to depths at most $d$. Then $C\le K R^2 b(4d)38^{4d}$
and $\log F\le R^2(4d\log 9+\log 2+\log 3)$. This gives the area law
with a uniform constant when $\Delta$ is bounded below.

### Proof of (1)

Read each board upwards, skipping holes. Each other label contributes a
positive generator in the signed alphabet of §5 of the word estimate.
No cancellations occur. The alphabet has at most $9\cdot2=18$ symbols,
including unused ones, so $2(18+1)=38$. A nonzero matrix element of
$H_{\rm col}$ preserves every word. A contact changes the $i$th word
by at most $4r_{ij}$ end edits, by deleting the old ends and adding the
new ones. The exterior term has zero cost.

Fix all extra labels. For a column zero mode $v$ and a board $x$ with
a hole immediately below an occupied rung, let $t$ be the result of
lowering the particle. The link equation gives $v(t)=2v(x)$. For two
solutions $v,w$, consider
$$
 D(x,x')=v(x)w(x')-w(x)v(x')
$$
on pairs with the same tuple of words. At a positive maximum of $|D|$,
neither board can admit a downward move, since this doubles $|D|$.
Both boards must be packed against the bottom. The word tuple then fixes
both boards identically, giving $D=0$, a contradiction. This proves rank
at most one on each record without any choice of a path of moves.

As a concrete example the three boards $oab,aob,abo$ for colours $a,b$
have the same record and amplitudes in the ratio $1:2:4$. The reversed
order $ba$ for $a\ne b$ belongs to another record. For any legal record
one may also see existence directly by giving each board amplitude
$2^{\sum_{\rm occupied}(R-k)}$ and all other records zero. Only the
upper bound on the rank is needed below.

Group rows of the coefficient matrix $M_{xy}=\Omega(x,y)$ by retained
words, full side board, side bits and bottom labels. At fixed exterior
index the regional equation implies the column equations on every
slice. The minor identity therefore applies to every pair of rows in a
group. For rows $c_x v$ replace the whole group by
$(\sum_x|c_x|^2)^{1/2}v$, using a zero row for a vanishing group.
This preserves $M^*M$. The compressed matrix has one row per group with
squared norm equal to its probability. By equality of the nonzero
spectra of $MM^*$ and $M^*M$, followed by the entropy bound for a
diagonal measurement, the entropy is at most the Shannon entropy of
these groups. Each retained tuple has at most $F$ groups. The
[weighted word bound](word-record-area-law.md) applied to their
probabilities gives (1). The gap estimate uses the original $H$ and
$\Omega$ throughout. The row compression is used only for the entropy.

## 4. A connected choice of contacts

Make each bottom qutrit $a_i$ part of a split rung by adjoining one
exterior qutrit $b_i$. Give this rung height zero. Include its guard, a
pin $2N_{i,0}$ with $N=I-|o\rangle\langle o|$, and the link $T$ between
levels zero and one. Here $N$ is in the pair basis. On the side add one
exterior qubit $t_k$ per height and a crossing field
$Q_k=I-|00\rangle\langle00|_{s_k,t_k}$. Finally include
$$
 \sum_{(i,j)\in E} N_{i,0}N_{j,0} + \sum_{k=1}^R N_{i_0,k} Q_k .
$$
For bounded-degree local interactions choose $E$ to contain the
nearest-neighbour edges of the bottom square once each and choose $i_0$
along the edge next to the side chain. The support graph is connected.
The gap proof works for any finite $E$ and any $i_0\in I$.

These are genuine crossing terms. For instance the physical hole
projection on the split rung has a nonzero matrix element between
$|01\rangle$ and $|10\rangle$. The physical change of basis applies
$U$ to each split rung and groups all inside spins together. Deleting
the guards and pins at zero, the links from zero to one, the $Q_k$
and both displayed sums leaves exactly $H_A\otimes I$. The pin and
the first link fail to commute even on allowed labels. In the basis
$|o,c\rangle,|c,o\rangle$ their matrices are
$$
 \begin{pmatrix}0&0\\0&2\end{pmatrix},
 \qquad
 \begin{pmatrix}4&-2\\-2&1\end{pmatrix}.
$$

The all-hole board with all side qubits zero minimizes every term.
For the full gap, on a bond write $P_{01}$ for the projector onto a
hole followed by an occupied rung, and $P_{10}$ for the reverse.
On each active block
$$
 T-(2P_{01}-P_{10})=2\begin{pmatrix}1&-1\\-1&1\end{pmatrix}\succeq0 .
$$
Both sides of the comparison vanish on equal occupancies.
For occupations $p_k\in\{0,1\}$ and starts $u_k=(1-p_k)p_{k+1}$ the
corresponding bound for a column is
$$
 2p_0+\sum_{k=0}^{R-1}\big(2u_k-p_k(1-p_{k+1})\big)
 =p_0+p_R+\sum_{k=0}^{R-1}u_k .
$$
Every nonempty column costs at least one, including those with forbidden
labels. The sum of fields costs at least one on any nonempty side
configuration. Thus the full operator dominates the identity minus the
vacuum projection. All other terms are positive and kill the same
vector. This proves both uniqueness and the uniform gap. No assumption
on overlaps of distinct move projections enters the proof.

In physical coordinates the normalized vector is a product of singlets
and empty qubits. It factorizes across whole rungs despite the coupling
of the interactions. Its reduced state is uniform on the $2^{|I|}$
binary strings of inside halves, with the other inside registers fixed.
Consequently $S(\rho_A)=|I|\log 2$. This example has an exterior of area
size and exhibits saturation. The utility of (1) is for unrestricted
exterior size.

## 5. Relation to earlier work

The area-law question is formulated for regions of pure ground states
of gapped local systems in [Wilming and Eisert, arXiv:1809.10156v2,
Eq. (1)](https://arxiv.org/pdf/1809.10156v2). Their Theorem 1 assumes
the entropy bound to obtain compression. [Anshu, Arad and Gosset,
arXiv:2103.02492v3, Eq. (41) and Theorem 4.4](https://arxiv.org/pdf/2103.02492v3)
consider a two-dimensional plaquette-projector system with a unique
frustration-free ground state, bounded site dimension and uniform local
gap. They obtain a near-linear entropy bound for a vertical cut. Our
hypotheses specify the regional interactions and allow a vanishing
regional gap.

Biased hopping and gapless boundary excitations have precedents.
[Bachmann, Hamza, Nachtergaele and Young, arXiv:1410.0398v1,
Eqs. (2.4)–(2.6)](https://arxiv.org/pdf/1410.0398v1) use the same
two-state line at parameter $1/2$ in the one-species product-vacuum
model, together with a penalty on double occupancy. Their Proposition 2.4
gives a gapless GNS Hamiltonian on a slanted half-plane for
$\lambda_1=\lambda_2\in(0,1)$. Here occupied neighbours can carry an
arbitrary colour sequence. The finite separation in §4 uses a different
mechanism. The contributions developed here are the rank-one argument
for the colour records, its use with the global-gap word estimate and
the simultaneous verification of the finite model's properties.
No priority claim is made for the individual ingredients.

## 6. Reproduction and scope

The main declarations are in
[the BellColumns directory](../../TNLean/PEPS/Examples/BellColumns)
under the namespace `BellColumns`. The entropy comparison for grouped rows
is in [WordRecord/Compression.lean](../../TNLean/PEPS/AreaLaw/WordRecord/Compression.lean).

| Claim | Declarations |
|---|---|
| Antisymmetric encoding and absence of site products | `U_mem_unitaryGroup`, `eq_zero_of_product`, `eq_zero_of_rung_product` |
| Locality, positivity and comparison for biased hops | `hop_mem_supportedOperators`, `hop_posSemidef`, `hopSource_le_hop`, `one_le_score`, `penalty_le_pinned` |
| Regional kernel and gap | `regional_dimension`, `regional_slices`, `Slow.groundSpace_eq`, `Slow.exists_slow_vector`, `regional_gap_le`, `exists_regional_gap` |
| Readable records and legal moves | `record_eq_of_link_ne_zero`, `allowed_iff_of_record_eq`, `record_eq_of_bulk_ne_zero`, `interior_record_of_bottom_link_ne_zero` |
| Rank at most one | `exists_lowering`, `eq_of_packed_of_record_eq`, `minor_eq_zero` |
| Entropy of grouped outcomes | `WordRecord.entropy_le_of_minors`, `WordRecord.entropy_le_of_compression` |
| General finite bound (1) | `entropy_le_of_faces` |
| Site basis, cut and entropy | `decode_unitary`, `decode_vacuum`, `ground_norm`, `ground_entropy`, `regional_ground`, `joined_sub_crossing` |
| Explicit full spectrum bound and terms | `sum_joinedTerm`, `joined_frustration_free`, `not_commute`, `joined_gap` |

Run from the repository root with its pinned toolchain.

```bash
scripts/lake_build_locked.sh TNLean.PEPS.Examples.BellColumns.AreaLaw \
  TNLean.PEPS.Examples.BellColumns.Joined TNLean.PEPS.Examples.BellColumns.Gap
python3 scripts/check_bell_columns.py
scripts/check_policies.sh
python3 scripts/blueprint_decls.py
```

The three Lean targets build. The following local check uses only the
standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

```bash
lake env lean --stdin <<'LEAN'
import TNLean.PEPS.Examples.BellColumns.AreaLaw
import TNLean.PEPS.Examples.BellColumns.Joined
import TNLean.PEPS.Examples.BellColumns.Gap
#print axioms BellColumns.entropy_le_of_faces
#print axioms BellColumns.joined_gap
#print axioms BellColumns.joined_frustration_free
#print axioms BellColumns.not_commute
#print axioms BellColumns.joined_sub_crossing
#print axioms BellColumns.ground_entropy
#print axioms BellColumns.regional_dimension
#print axioms BellColumns.eq_zero_of_rung_product
#print axioms BellColumns.exists_regional_gap
LEAN
```

The independent Python check uses rational elimination for all legal
single-column words at heights one through six. The counts are
$3,7,15,31,63,127$. It checks the proposed weights, regional nullity one
per word, the pinned operator inequality and the side trial quotient.
The all-height claims above follow from the Lean proofs. The explicit
formula for a nonzero vector for every legal word, the geometric placement
and degree counts, and the substitution of the cubic size bounds into (1)
are arguments in this note. The finite inequality itself takes no
assumption about the number of zero modes per word, record readability,
or any local gap.
