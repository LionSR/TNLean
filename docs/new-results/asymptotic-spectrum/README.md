# The asymptotic spectrum of quantum matter

*Research note, 27 December 2026. Status: working draft. Every statement is labelled by how
it is established; see [Status of the statements](#status-of-the-statements). Nothing here
has been refereed.*

## Summary

Strassen's theory orders tensors by restriction (one linear map per party), adds them by
direct sum, multiplies them by tensor product, and shows that conversion of large powers is
decided by the *spectral points*: the monotone maps $F$ to $\mathbb R_{\ge 0}$ that are
additive and multiplicative. A *price* is $\log_2 F$. This note carries the theory to
many-body states and tensor networks, where the tensor product is **stacking** of layers,
the direct sum is a **superposition of macroscopically distinct sectors**, and a tensor
network with bond dimensions $D_e$ is a restriction of entangled pairs placed on its bonds.

What is obtained:

1. **A complete answer in one dimension (Theorems 1–3).** Under translation-invariant
   local maps with blocking, a matrix product state is determined by the multiset
   $\{D_j\}$ of bond dimensions of its ergodic sectors, up to the amplitudes of the
   sectors. Conversion is bin packing. The spectrum is the half-line $[1,\infty]$, its
   points are the values $\zeta_A(\alpha)=\sum_j D_j^{\alpha}$ of one Dirichlet polynomial,
   and stacked conversion with a sublinear number of extra qubit-bond layers is possible
   exactly when $\zeta_A\ge\zeta_B$ on $[1,\infty)$. The extra layers cannot be dropped. The
   optimal rate is $\inf_{\alpha\ge1}\log\zeta_A(\alpha)/\log\zeta_B(\alpha)$.
2. **What translation invariance costs (Theorem 4).** Without translation invariance,
   conversion of the same states on a ring is decided by $\alpha=2$ alone (the Schmidt
   rank); the obstructions with $1\le\alpha<2$ exist only for uniform maps. Stacks of a bond-dimension-5 state convert into the superposition of a
   bond-3 and a bond-4 state if the maps may depend on the site, and never if they may not.
3. **The bond dimension a PEPS needs under stacking (Theorems 5–6).** For every state,
   $\log D_\infty(\psi)=\max_F \log F(\psi)/\ell_F(G)$: price divided by the spectral length
   of the network. For a superposition of injective PEPS with bond dimensions $E_k$ on a
   graph of edge connectivity $\lambda$,
   $D_\infty=(\sum_k E_k^{\lambda})^{1/\lambda}$: bond dimensions of superposed sectors add
   in $\ell^{\lambda}$. A GHZ state needs $2^{1/\lambda}$ per layer, $2^{1/4}$ on the square
   lattice.
4. **A wiring bound for tensor networks of any geometry (Theorem 7).** The total bond
   length $\sum_e |e|\log D_e$ of any tensor network drawn in space is at least the integral
   of the log Schmidt rank (or the entanglement entropy) of the state over all hyperplane
   cuts. A lattice PEPS is wiring-optimal for an injective state, any network for a state
   with logarithmic entanglement needs wiring of order $L\log L$, which a MERA has, and a
   shared bit costs at least the mean width of its sites.
5. **A no-go (Theorem 8).** Where the trivial state can be obtained from every state, no
   spectral point distinguishes an invertible phase from the trivial one. The invariants of
   symmetry-protected phases are units of the semiring and cannot be prices.
6. **Coarse-graining produces tensor powers (Theorem 9).** In dimension $d\ge2$ blocking a
   nearest-neighbour lattice of entangled pairs by $L$ gives its $L^{d-1}$-th power, and a
   general lattice of pairs gives this up to lower-order wires. Strassen's limit is the
   scaling limit, and the rates between two such lattices for a given block geometry are
   decided by the $d$ fluxes through the faces of the block.

The substantive new items are the bin-packing classification with its stacking criterion,
the $\ell^{\lambda}$ law, and the gap between uniform and site-dependent maps. Theorem 5 is
Strassen's rate formula applied to pairs on a graph in the setting of [CLSWW24]; Theorem 2
rests on the classical fact that a monotone completely multiplicative function is a power;
the cut integration behind Theorem 7 is sketched in the introduction of [OAI26]; Theorem 8
is a two-line observation.

What is **not** obtained is listed in [Open problems](#open-problems). The main ones: the
bulk exponent of two-dimensional lattices, flow–cut gaps for lattices at the scale of single
sites, and the spectrum of symmetric states.

## Prior work, and what was checked

Checked on 27 December 2026 with the Delphi index, arXiv listings and hexagonmath.org. The
check found no work that defines an asymptotic spectrum for translation-invariant states,
matrix product states, PEPS or phases of matter, and none that relates prices to stacking of
phases or to PEPS bond dimension on a lattice. This is "not found", not "proved absent";
cond-mat is covered less well than quant-ph by the index used.

What exists and is used here:

- Strassen's duality theorem [Str88], the min-cut formula of Vrana and Christandl for
  distilling GHZ states from pairs on a graph [VC17], and the fundamental theorem of matrix
  product states [CPSV17].
- The resource theory of tensor networks of Christandl, Lysikov, Steffan, Werner and
  Witteveen [CLSWW24] treats a tensor network as a restriction of an entanglement structure
  and considers its asymptotic conversions on a fixed hypergraph. The first paragraph of
  Section 2 below is theirs. Their "folding" is the grouping of sites used in Theorem 9.
- OpenAI's *Euclidean geometry in the asymptotic spectrum of tensors* [OAI26] introduces
  prices, wire metrics and placements. Its Section 2 (wire pseudometric, the bound for
  ordinary sums) is elementary and is used freely. Its existence theorem for Euclidean
  prices has a nonconstructive proof by contradiction, which I have not verified;
  **nothing below depends on it** except the two remarks marked *conditional*.
- The finite-party question of which metrics are wire metrics is already studied in the
  follow-up literature: Zhou [Zho26] (metric optimisation for graph tensors) and the
  AI-generated hexagon preprint 2612.02354 [Whe26], which treats the Okamura–Seymour instance
  on $K_{2,3}$ and shows that restriction beats routing there. I had reached the same
  five-party reduction independently before finding that preprint; it is theirs, and
  Section 6 only cites it.

## 1. Setting

**Tensors.** Fix a finite set $V$ of parties. A tensor is a vector
$\psi\in\bigotimes_{v\in V}\mathbb C^{X_v}$. Write $\varphi\le\psi$ (*restriction*) if
$\varphi=(\bigotimes_v A_v)\psi$ for linear maps $A_v$. The tensor product groups the local
spaces at each party, and the direct sum $\psi\oplus\varphi$ uses the local spaces
$\mathbb C^{X_v}\oplus\mathbb C^{Y_v}$, so the summands sit in separate blocks at every
party. A *spectral point* $F$ is monotone under restriction, multiplicative, additive, with
$F(0)=0$ and $F(1)=1$. The flattening rank $\operatorname{rk}_S$ across a cut
$\emptyset\ne S\subsetneq V$ is a spectral point. $E_{ab}(q)=\sum_{i<q}e_i\otimes e_i$ is the
*wire* of dimension $q$ between $a$ and $b$, and $d_F(a,b)=\log_2F(E_{ab}(2))$ is a
pseudometric [OAI26, §2]. $\mathrm{GHZ}_r=\sum_{i<r}\bigotimes_v e_i$ is the integer $r$ of
the semiring.

**Strassen duality** [Str88]. Write $\psi\gtrsim\varphi$ if
$\psi^{\otimes(n+o(n))}\ge\varphi^{\otimes n}$. Then $\psi\gtrsim\varphi$ if and only if
$F(\psi)\ge F(\varphi)$ for every spectral point $F$.

**Physical reading.** Restriction is conversion by local operations with postselection
(SLOCC). The tensor product of two states on the same lattice is their stack. The direct
sum is a superposition whose branches can be told apart at every site, as in a
symmetry-broken ground space.

**Formalization.** `TNLean/Spectrum/Restriction/` contains the restriction preorder, the
direct sum and the flattening rank as a spectral point; `TNLean/Spectrum/BinPacking/`
contains the packing preorder of Section 3 and its spectral points. See
[Status of the statements](#status-of-the-statements) for exactly what is proved there.

## 2. Tensor networks as restrictions, and the price of a network

For a graph $G=(V,E)$ and bond dimensions $D=(D_e)$ let $W_G(D)=\bigotimes_e E_e(D_e)$, the
state of entangled pairs on the bonds. A state $\psi$ on $V$ is a PEPS on $G$ with bond
dimensions $D$ if and only if $\psi\le W_G(D)$: the PEPS tensor at $v$ is the map $A_v$
[CLSWW24]. Two consequences are immediate.

**Lemma 1 (injective PEPS are pairs).** If every $A_v$ is injective then $\psi\le W_G(D)$
and $W_G(D)\le\psi$. So an injective PEPS is equivalent to the pairs on its bonds, and every
spectral point takes the value $F(\psi)=\prod_e D_e^{\,d_F(e)}$ on it.

*Proof.* Apply left inverses of the $A_v$; then use multiplicativity and
$F(E_e(q))=q^{d_F(e)}$. $\square$

**Lemma 2 (price of a network).** If $\psi$ is a PEPS on $G$ with bond dimensions $D$, then
for every spectral point $F$
$$\log_2F(\psi)\ \le\ \sum_{e\in E} d_F(e)\,\log_2 D_e .$$
For $F=\operatorname{rk}_S$ this is the usual bound of the Schmidt rank by the bonds cut.

**Definition.** For a connected graph $G$ let $\operatorname{bd}_G(\psi)$ be the least $D$
with $\psi\le W_G(D,\dots,D)$. It is submultiplicative under stacking, so
$$D_\infty(\psi)=\lim_{n\to\infty}\operatorname{bd}_G(\psi^{\otimes n})^{1/n}$$
exists (Fekete). This is the bond dimension *per layer* that a stack of many copies needs.
Let $\ell_F(G)=\sum_{e\in E}d_F(e)$ be the length of the network at the spectral point $F$,
and $\lambda(G)$ the edge connectivity.

**Theorem 5 (price over length).** For every nonzero state $\psi$ on a connected graph $G$,
$$\log_2D_\infty(\psi)=\max_F\ \frac{\log_2F(\psi)}{\ell_F(G)} ,$$
the maximum over all spectral points. Moreover $\ell_F(G)\ge\lambda(G)$ for every $F$, with
equality for the flattening rank across a minimum cut.

*Proof.* "$\ge$" is Lemma 2 applied to $\psi^{\otimes n}$. For "$\le$" take integers $p,q$
with $p/q$ larger than the right-hand side. Then
$F(W_G(2)^{\otimes p})=2^{p\,\ell_F(G)}\ge F(\psi^{\otimes q})$ for all $F$, so by duality
$W_G(2^{p(n+o(n))})\ge\psi^{\otimes qn}$ and $\log_2D_\infty\le p/q$. The maximum is attained
because the spectrum is compact and $\ell_F(G)\ge\lambda(G)>0$. The last inequality is the
theorem of Vrana and Christandl [VC17]: $W_G(2)\gtrsim\mathrm{GHZ}_2^{\otimes\lambda(G)}$,
hence $\ell_F(G)\ge\lambda(G)\log_2F(\mathrm{GHZ}_2)=\lambda(G)$. $\square$

**Theorem 6 (the $\ell^{\lambda}$ law).** Let $G$ be connected with edge connectivity
$\lambda$, and let $\psi=\bigoplus_{k=1}^{r}\psi_k$ where $\psi_k$ is an injective PEPS on
$G$ with all bond dimensions equal to $E_k$. Then
$$D_\infty(\psi)=\Big(\sum_{k=1}^{r}E_k^{\lambda}\Big)^{1/\lambda}.$$
In particular $D_\infty(\mathrm{GHZ}_r)=r^{1/\lambda}$. More generally
$\max_S \operatorname{rk}_S(\psi)^{1/|\partial S|}\le D_\infty(\psi)\le
\widetilde R(\psi)^{1/\lambda}$ for every state, with $\widetilde R$ the asymptotic rank; so
$D_\infty(\mathrm W)=2^{1/\lambda}$ for the W state as well.

*Proof.* By Lemma 1 and additivity, $F(\psi)=\sum_kE_k^{\ell_F(G)}$, so Theorem 5 gives
$\log D_\infty=\max_F\log\lVert E\rVert_{\ell_F(G)}$, where
$\lVert E\rVert_p=(\sum_kE_k^p)^{1/p}$ decreases in $p$. Since $\ell_F(G)\ge\lambda$ with
equality at a minimum cut, the maximum is $\log\lVert E\rVert_\lambda$. For the general
bounds use Lemma 2 at flattening ranks, and
$W_G(2)^{\otimes m}\gtrsim\mathrm{GHZ}_{2^{\lambda m}}\gtrsim\psi^{\otimes n}$ when
$\lambda m>n\log_2\widetilde R(\psi)$. The W state has border rank 2 and all its cut ranks
equal 2. $\square$

| state on $G$ | one layer | per layer in a stack, $D_\infty$ |
|---|---|---|
| injective PEPS, bond $D$ | $D$ | $D$ |
| GHZ, open chain ($\lambda=1$) | 2 | 2 |
| GHZ, ring ($\lambda=2$) | 2 | $\sqrt2$ |
| GHZ, square-lattice torus ($\lambda=4$) | 2 | $2^{1/4}$ |
| GHZ $\otimes$ (bond-2 injective PEPS), square lattice | $\le 4$ | $2^{5/4}$ |
| bond-3 $\oplus$ bond-4 injective, ring | $\le 7$ | $5$ |
| bond-3 $\oplus$ bond-4 injective, square lattice | $\le 7$ | $(3^4+4^4)^{1/4}\approx4.28$ |

The one-layer column lists the obvious representation (block-diagonal bonds); the least
one-layer bond dimension is not determined here. A topologically ordered $G$-injective PEPS
has cut rank $|G|^{|\partial S|-1}$ on a disc-like region, so its $D_\infty$ is at least
$|G|^{1-1/|\partial S|}$, which is below $|G|$ on every finite lattice and tends to $|G|$
as the lattices grow: the topological correction lowers the cost per layer by a vanishing
amount.

The stacked representations are not translation invariant. In one dimension, and for maps
uniform over all tori, Section 3 shows that this is unavoidable; in the bulk of
two-dimensional lattices it is open (Problem 1).

## 3. One dimension: the Dirichlet semiring

**Objects.** An MPS tensor is a tuple $A=(A_i)_{i\in\alpha}$ of $D\times D$ matrices over a
finite alphabet $\alpha$, with states $V_N(A)=\sum_{i_1\dots i_N}
\operatorname{tr}(A_{i_1}\cdots A_{i_N})\,e_{i_1}\otimes\dots\otimes e_{i_N}$ on rings of
every length $N$. Tensors with the same states for all $N$, up to relabelling of the
alphabet, are identified.
$A\oplus B$ lives on the disjoint union of the alphabets with block-diagonal matrices
($A_i\oplus0$ and $0\oplus B_j$), and $(A\otimes B)_{(i,j)}=A_i\otimes B_j$. Then
$V_N(A\oplus B)=V_N(A)\oplus V_N(B)$ and $V_N(A\otimes B)=V_N(A)\otimes V_N(B)$, and the
classes of MPS tensors form a commutative semiring. $A^{(\ell)}$ is $A$ blocked $\ell$ times.

**Conversion.** $A\ge B$ (*uniform translation-invariant restriction*) if there are
$\ell\ge1$ and one linear map $P:(\mathbb C^{\alpha})^{\otimes\ell}\to
(\mathbb C^{\beta})^{\otimes\ell}$ with $V_{\ell N}(B)=P^{\otimes N}V_{\ell N}(A)$ for all
$N$. Equivalently $B^{(\ell)}$ has the same states as the tensor $P\cdot A^{(\ell)}$, whose
matrices are the linear combinations $\sum_iP_{ji}A^{(\ell)}_i$.

**The wire tensor.** $M_D$ has alphabet $[D]\times[D]$ and matrices $(M_D)_{ab}=|a\rangle
\langle b|$. $V_N(M_D)$ is the ring of $N$ wires of dimension $D$. $M_D\otimes M_E=M_{DE}$.

**Lemma 3 (sectors).** Let $A$ be in canonical form, with pairwise inequivalent normal
blocks $A_1,\dots,A_r$ of bond dimensions $D_1,\dots,D_r$, each occurring once. Then for
some $\ell$, $A^{(\ell)}\ge\bigoplus_jM_{D_j}$ and $\bigoplus_jM_{D_j}\ge A^{(\ell)}$.

*Proof.* After blocking, a basis of normal tensors is block injective: the matrices
$A^{(\ell)}_i$ span $\bigoplus_jM_{D_j}(\mathbb C)$ [CPSV17]. The matrices of
$(\bigoplus_jM_{D_j})^{(\ell)}$ span the same space. Two tuples of matrices with the same
span are related by linear maps on the physical index in both directions. $\square$

**Sector amplitudes.** In general $V_N(A)=\sum_jc_j(N)V_N(A_j)$ over the inequivalent
normal blocks of a blocked tensor, with amplitudes $c_j(N)=\sum_q\mu_{jq}^N$. One uniform
map cannot change an amplitude that is not of the form $c^N$: the tensor with the single
matrix $\mathbf 1_2$ has $V_N=2$ and is not equivalent to the unit. Theorems 1–3 are stated
for *multiplicity-free* tensors (each $c_j\equiv1$ after rescaling the blocks), for which
Lemma 3 is exact. For periodic tensors the blocking restricts the lengths to multiples of
$\ell$. Where a statement is meant up to sector amplitudes, it says so: $A\succeq B$ means
that for some $\ell$ and $P$ the tensors $P\cdot A^{(\ell)}$ and $B^{(\ell)}$ have the same
inequivalent normal blocks with amplitudes that are not eventually zero. The "only if"
proof of Theorem 1 applies to $\succeq$ as well, since each target sector still needs a
block of the source. I have not checked that $\succeq$ is compatible with $\oplus$ in all
cases (amplitudes may vanish along subsequences), so it is used only in Section 5 and only
for the statements made there.

So the equivalence class of a state is a finite multiset $\{D_1,\dots,D_r\}$ of positive
integers: $a=\sum_j[D_j]$ with $[D][E]=[DE]$. This is the semiring $\mathfrak D=\mathbb N[\mathbb
N_{>0}^{\times}]$ of Dirichlet polynomials with nonnegative integer coefficients.

**Theorem 1 (conversion is bin packing).** $\bigoplus_jM_{D_j}\ge\bigoplus_kM_{E_k}$ if and
only if the items $E_k$ can be distributed over bins of capacities $D_j$: there is a map
$k\mapsto j(k)$ with $\sum_{k:\,j(k)=j}E_k\le D_j$ for every $j$.

*Proof.* *If.* Inside $M_{D_j}(\mathbb C)$ choose the block-diagonal subalgebra
$\bigoplus_{k:\,j(k)=j}M_{E_k}(\mathbb C)$. The map $P$ that keeps a matrix unit
$|a\rangle\langle b|$ of the $j$-th summand when $a,b$ lie in the same block and sends it to
zero otherwise gives $P\cdot\bigoplus_jM_{D_j}=\bigoplus_kM_{E_k}$, with $\ell=1$.

*Only if.* Let $C=P\cdot(\bigoplus_jM_{D_j})^{(\ell)}$ have the same states as
$T=(\bigoplus_kM_{E_k})^{(\ell)}$. The matrices of $C$ lie in $\bigoplus_jM_{D_j}(\mathbb
C)$, so $V_N(C)=\sum_jV_N(C^{(j)})$ with $C^{(j)}$ a tuple in $M_{D_j}(\mathbb C)$. Bring
each $C^{(j)}$ to block upper-triangular form with irreducible diagonal blocks; only the
diagonal blocks contribute to $V_N$, and their sizes add up to at most $D_j$. After a
further blocking by some $p$, applied to $C$ and to $T$ alike (so $N$ runs over multiples
of $p$), each irreducible block is a direct sum of normal blocks, of the same total size;
nilpotent blocks contribute nothing. Collect equivalent normal blocks:
$V_N(C)=\sum_gc_g(N)V_N(B_g)$ with $B_g$ pairwise inequivalent and
$c_g(N)=\sum_q\mu_{gq}^N$, one term for each occurrence. The summands $M_{E_k}^{(\ell p)}$
of $T$ are normal and pairwise inequivalent, because they are supported on disjoint sets
of words. The states of pairwise inequivalent normal tensors are linearly independent for
large $N$ [CPSV17]. Hence each target summand is equivalent to some $B_{g(k)}$ with
$c_{g(k)}(N)=1$ for all large $N$, which requires at least one occurrence, whatever the
weights (roots of unity, moduli different from one, cancellations). Choose one occurrence
for each $k$; it is a diagonal block of some $C^{(j(k))}$ of size $E_k$, and different $k$
give inequivalent, hence different, blocks. So $\sum_{k:\,j(k)=j}E_k\le D_j$. $\square$

The packing order is compatible with $+$ and with the product, so $\mathfrak D$ is a
preordered semiring. It is not a Strassen preorder: $[2]\not\le n$ for every integer $n$,
since a GHZ state has no entanglement to give. The element $[2]$ is *power universal*:
every $a$ is below a power of $[2]$.

**Theorem 2 (the spectrum is $[1,\infty]$).** The monotone semiring homomorphisms
$\mathfrak D\to\mathbb R_{\ge0}$ are exactly
$$\zeta_a(\alpha)=\sum_jD_j^{\alpha},\qquad 1\le\alpha<\infty .$$
The normalized limit $\alpha\to\infty$ is the tropical point $\max_jD_j$, which is monotone,
multiplicative, and takes maxima on sums.

*Proof.* A homomorphism is $a\mapsto\sum_jf(D_j)$ with $f$ completely multiplicative and
$f(1)=1$. Monotonicity is the condition $\sum_kf(E_k)\le f(D)$ whenever $\sum_kE_k\le D$.
Then $f$ is nondecreasing and $f(D)\ge D$. Put $\alpha=\log_2f(2)\ge1$. For $n\ge2$ and
$k\ge1$ choose $m$ with $2^m\le n^k<2^{m+1}$; then $f(2)^m\le f(n)^k\le f(2)^{m+1}$, and
letting $k\to\infty$ gives $f(n)=n^{\alpha}$. Conversely $x\mapsto x^{\alpha}$ is
superadditive on $[0,\infty)$ for $\alpha\ge1$. $\square$

The points have familiar meanings. $\zeta_a(1)$ is the total bond dimension, $\zeta_a(2)$ is
the Schmidt rank of a long interval of a long ring, and $\zeta_a(\infty)$ is the largest
sector. The number of sectors $\zeta_a(0)$ is *not* monotone: a local projection turns an
injective state into a GHZ state.

**Theorem 3 (stacking).** For nonzero $a,b\in\mathfrak D$ the following are equivalent.

1. $\zeta_a(\alpha)\ge\zeta_b(\alpha)$ for all $\alpha\in[1,\infty)$.
2. $a^{n}\,[2]^{o(n)}\ge b^{n}$ for all $n$: stacks of $n$ copies convert, with a sublinear
   number of extra qubit-bond layers.

If $\zeta_b(1)>1$, the optimal rate is
$$R(a\to b)=\sup\{m/n:\ a^{n}[2]^{o(n)}\ge b^{m}\}=\inf_{\alpha\in[1,\infty)}
\frac{\log\zeta_a(\alpha)}{\log\zeta_b(\alpha)} .$$
The slack cannot be dropped: for $a=2[3]$ and $b=3[2]$ condition 1 holds, with equality at
$\alpha=1$, but $a^n\not\ge b^n$ for every $n$, because $2^n\lfloor1.5^n\rfloor<3^n$.

*Proof.* (2) implies (1) by Theorem 2. For the converse, describe $a^n$ by types. Let $a$
have $m_D$ sectors of bond dimension $D$. For a probability vector $\nu$ on the values $D$,
the power $a^n$ contains $2^{n(H(\nu)+\sum_D\nu_D\log m_D)+o(n)}$ bins of size
$2^{n\sum_D\nu_D\log D}$. Let $g_a(y)$ be the largest exponent of the number of bins of
log-size $y$; it is concave, and
$\log\zeta_a(\alpha)=\max_y[g_a(y)+\alpha y]$. Define $g_b$ likewise for the items. A bin of
log-size $y$ holds $2^{n(y-x)}$ items of log-size $x\le y$. There are polynomially many
types, so $b^n$ packs into $a^n[2]^{o(n)}$ as soon as, for each $x$,
$$g_b(x)+x\ \le\ \widehat G_a(x):=\max_{y\ge x}\,[g_a(y)+y].$$
$\widehat G_a$ is concave, nonincreasing and upper semicontinuous, hence the infimum of its
affine majorants of slope $-\beta\le0$:
$\widehat G_a(x)=\inf_{\beta\ge0}[\log\zeta_a(1+\beta)-\beta x]$, because
$\sup_x[\widehat G_a(x)+\beta x]=\sup_y[g_a(y)+(1+\beta)y]$. On the other hand
$g_b(x)+x\le\log\zeta_b(1+\beta)-\beta x$ for every $\beta\ge0$. So (1) gives the displayed
condition. Three points of bookkeeping use the slack, and $O(\log n)$ extra layers suffice.
A bin of size $S$ holds $\lfloor S/s\rfloor\ge S/(2s)$ items of size $s\le S$. Item types
compete for the same bins: split every bin into $T$ sub-bins, one for each of the
$T=\mathrm{poly}(n)$ item types, at the cost of a factor $T$ in size. The maximizing $y$ is
rounded to a type of $a^n$ whose size is at least the item size, which changes the
exponents by $o(n)$. The rate formula is the same argument for $b^{rn}$. $\square$

`check_packing.py` compares the criterion with explicit first-fit packings of the powers
for 400 random pairs and $n\le6$: no pair that violates (1) packs, as the theorem requires,
and every pair that satisfies (1) with a margin packs for some $n\le6$ with one extra
layer $[2]$. This is a consistency check at small $n$, not a test of the $o(n)$ statement.

**Examples.**

- $[D]\to[E]$ at rate $\log D/\log E$, and $[D]\to2[1]$ (GHZ) at rate $\log_2D$.
- $2[1]\to[2]$ at rate $0$: a GHZ state is not a source of entanglement.
- $[6]+[7]\not\ge3[4]$, but $([6]+[7])^{2}\ge(3[4])^{2}$: bins $49,42,42,36$ hold nine items
  of size $16$.
- $[5]$ and $[3]+[4]$: $\zeta(1)$ is $5<7$, so no stack of bond-5 states converts into the
  superposition, although the Schmidt ranks $25=9+16$ allow it.

**Theorem 4 (the cost of translation invariance).** Fix a ring of $N\ge3$ sites and allow
a different map at each site. Then for the wire rings,
$$M_D\ \gtrsim\ \bigoplus_kM_{E_k}\quad\Longleftrightarrow\quad\sum_kE_k^{2}\le D^{2}.$$
On these states a spectral point of the ring takes the value
$\sum_kE_k^{\ell_F(C_N)}$ with $\ell_F(C_N)\ge2$, and only the exponent $2$ decides
conversion. With uniform maps the exponents are all $\alpha\ge1$, and those with
$1\le\alpha<2$ are obstructions that exist only because the map must be the same at every
site and for every $N$. (Which exponents above $2$ occur as $\ell_F(C_N)$ is a different
question; for $N=3$ it is the question whether $\omega>2$.)

*Proof.* The ring of wires is $W_{C_N}(D)$ and $\lambda(C_N)=2$. Apply Theorem 6:
$D_\infty(\bigoplus_kM_{E_k})=\lVert E\rVert_2$, and $M_D\gtrsim\psi$ if and only if
$D\ge D_\infty(\psi)$ by Theorem 5. $\square$

**Any dimension, uniformly.** Let $W^{d}(D)$ be the lattice of wires of dimension $D$ on
the edges of $\mathbb Z^{d}$, on tori of all sizes $L_1\times\dots\times L_d$ with
$L_i\ge1$, and consider conversion by one site map that works on every torus.

**Corollary 1.** $\bigoplus_jW^{d}(D_j)\ge\bigoplus_kW^{d}(E_k)$ uniformly on all tori if and
only if the $E_k$ pack into the $D_j$.

*Proof.* *If:* project each site onto the configurations whose $2d$ incident labels lie in
one block of a partition of $[D_j]$; on a connected torus all labels are then in the same
block. *Only if:* on the tori $L\times1\times\dots\times1$ the wires in the other directions
close on their own site and are local vectors, so the statement reduces to Theorem 1.
$\square$

The thin tori carry the whole argument, which is unsatisfactory physically. See Problem 1.

## 4. Wiring bounds: tensor networks of any geometry

Place the sites of a state at points $x_v\in\mathbb R^{m}$. A tensor network for $\psi$
may have any graph, may use auxiliary tensors without physical index at arbitrary points,
and has a bond dimension $D_e$ on each bond $e$, drawn as a segment of length $|e|$. Let
$\mu$ be the motion-invariant measure on hyperplanes of $\mathbb R^{m}$ normalized so that
the hyperplanes meeting a segment have measure equal to its length. For a hyperplane $H$
containing no site, let $\operatorname{rk}_H(\psi)$ be the Schmidt rank between the sites on
its two sides.

**Theorem 7 (wiring bound).** Every tensor network representing $\psi$ satisfies
$$\sum_e|e|\,\log D_e\ \ge\ \int\log\operatorname{rk}_H(\psi)\,d\mu(H)\ \ge\ \int S_H(\psi)\,
d\mu(H),$$
where $S_H$ is the entanglement entropy across $H$ of the normalized state (same base of
logarithm).

*Proof.* For almost every $H$ no tensor lies on $H$. The bonds whose segments meet $H$ are
the bonds between tensors on opposite sides, and cutting them gives
$\log\operatorname{rk}_H(\psi)\le\sum_{e\cap H\ne\emptyset}\log D_e$. Integrate, and use the
normalization of $\mu$ (Crofton's formula). $\square$

**Corollary 2 (examples).**

1. *Injective PEPS.* If $\psi$ is an injective PEPS on a graph drawn with straight bonds,
   the bound is an equality for that network: by Lemma 1,
   $\log\operatorname{rk}_H(\psi)=\sum_{e\cap H\neq\emptyset}\log D_e$. No tensor network of
   any geometry, with any auxiliary tensors, has less total wiring.
2. *Critical chains.* If the sites are $1,\dots,L$ on a line and $S(x)\ge\frac c3\ln x-c_0$
   for an interval of $x\le L/2$ sites, then every tensor network has
   $\sum_e|e|\ln D_e\ge\frac c3L\ln L-O(L)$. A binary MERA drawn with layer $k$ at height
   $2^{k}$ has wiring $O(L\log L)$. So for MERA states with logarithmic entanglement the
   MERA geometry is wiring-optimal up to a constant factor, and no network with wiring
   $o(L\log L)$ represents a state with this entropy, whatever its geometry. (A MERA of
   fixed bond dimension does not represent a critical ground state exactly; the statement is
   about states, not about Hamiltonians.)
3. *Volume laws.* A state on a line with $S(x)\ge s\,x$ for $x\le L/2$ needs wiring at least
   $sL^{2}/4$.
4. *A shared bit costs at least the mean width.* For $\mathrm{GHZ}_r$ on a set $S$ of sites,
   $\operatorname{rk}_H=r$ exactly when $H$ separates $S$, so the wiring is at least
   $W(S)\log r$, with $W(S)$ the measure of hyperplanes meeting the convex hull: the mean
   width normalized to give a segment its length. For sites in convex position in a plane,
   $W(S)$ is half the perimeter, and it is attained per copy by stacks: wires of dimension
   $2^{n/2+o(n)}$ along the perimeter give $\mathrm{GHZ}_2^{\otimes n}$ by [VC17], while one
   copy needs a Steiner tree.

Item 4 recovers the value "mean width" of [OAI26] as a lower bound without their existence
theorem, and as the exact asymptotic cost in the planar convex case, where it is Strassen's
theorem for the triangle and [VC17] in general. For sites not in a plane I do not know
whether the mean width is attained.

*Conditional remark.* If Euclidean prices $H(\psi;x)$ exist as stated in [OAI26, Theorem
1.1], then $\sum_e|e|\log_2D_e\ge H(\psi;x)$ for every network, and a sum of $M$ networks
whose wirings are at most $w$ satisfies $w\ge H(\psi;x)-W(S)\log_2M$. The content of the
Euclidean price beyond Theorem 7 is this statement about sums. How the two bounds compare
for a single network in general I have not determined; in the one example of [OAI26, §1.1]
the hyperplane average of the log rank is the larger. I have not verified the existence
theorem.

## 5. What prices cannot see: invertible phases

**Theorem 8 (no-go).** Let $(\mathcal S,+,\cdot,\le)$ be a preordered commutative semiring
in which $1\le x$ for every nonzero $x$. If $uv\sim1$ then $u\sim1$. In particular every
monotone homomorphism to $\mathbb R_{\ge0}$ takes the value $1$ on $u$.

*Proof.* $v\ge1$ gives $1\sim uv\ge u$, and $u\ge1$ by hypothesis. $\square$

The hypothesis says that the trivial state can be obtained from every state. For
restriction of tensors on a fixed set of parties it holds because every nonzero tensor
restricts to a product vector. For symmetric translation-invariant states it holds only
*up to sector amplitudes*, and I have checked it only for injective tensors: if $A$ is an
injective MPS tensor with an on-site symmetry acting on the bond by a projective
representation $V$, the identity of $\operatorname{End}(V)$ is invariant, the corresponding
linear functional on the physical index is equivariant, and it maps the state to $\dim V$
times a symmetric product state. The factor $\dim V$ cannot be removed by a uniform
symmetric map when $V$ is irreducible of dimension at least 2 (Schur's lemma forces the
single matrix of the image to be scalar). So in this case the theorem applies to the order
$\succeq$ of Section 3 and not to exact uniform restriction.

**Consequences.**

- Let the conversions be generated by symmetric finite-depth circuits, symmetric
  postselected local maps, and stacking, up to sector amplitudes. A symmetry-protected state $u$ has an inverse $v$
  with $u\otimes v$ in the trivial phase, so $u\sim1$: prepare $u\otimes v$ from a product
  state by a symmetric circuit and project $v$ onto a symmetric product state. All
  invertible phases are interconvertible, and the cohomology class is not a monotone.
- With symmetric translation-invariant restriction alone (no circuits), a state in the
  Haldane phase is a resource in the sense that $[V]\succeq1$ but $1\not\succeq[V]$: a
  symmetric map sends a product state to a product state. The values
  $\zeta(\alpha)=(\dim V)^{\alpha}$ see only the bond dimension and do not distinguish it
  from a bond-2 state in the trivial phase. The cohomology class is an obstruction at each
  finite number of copies, because a subrepresentation has the class of the ambient
  representation: $[V]^{n}\succeq[V']^{m}$ requires $\omega^{n}=\omega'^{m}$. It disappears at
  multiples of the orders of the classes. I have not worked out the resulting rates.
  TNLean's `isSameSymmetricGappedPhase_copies` is the related statement for phase
  equivalence: suitable numbers of copies of two symmetric normal states are in the same
  phase.
- A complete description of phases under stacking therefore has two parts of different
  nature: the *units* (invertible phases, classified by cohomology) and the *spectrum*
  (prices, which measure entanglement structure and the pattern of symmetry breaking).

For symmetry breaking one might try the Burnside marks: for a subgroup $K$,
$\varphi_{K,\alpha}(a)=\sum D_j^{\alpha}$ over the sectors fixed by $K$. They are additive
and multiplicative but **not monotone**: the symmetric functional $\langle+|$ at every site
maps the cat state $|0\cdots0\rangle+|1\cdots1\rangle$, whose two sectors are exchanged by
the $\mathbb Z_2$ symmetry, to a symmetric product state, so $\varphi_{G,\alpha}$ rises from
$0$ to $1$. Postselection restores a broken symmetry; symmetry breaking is not a resource
for symmetric restriction, and the only monotone homomorphisms I know on symmetric states
are the $\zeta(\alpha)$ themselves (Problem 3).

## 6. Lattices of pairs: coarse-graining is stacking

A translation-invariant lattice of pairs $\mathcal H$ on $\mathbb Z^{d}$ has $c_w$ qubit
wires from $s$ to $s+w$ for each site $s$ and each $w$ in a finite set. By Lemma 1 these
are, up to equivalence, the injective PEPS with long-range bonds, and they include the
renormalization fixed points with pair structure. Let
$$h_{\mathcal H}(n)=\sum_wc_w\,|\langle w,n\rangle| ,$$
the number of wires per unit area crossing a hyperplane with integer normal $n$, i.e. the
area-law coefficient of a flat cut. It is the support function of the zonotope
$\sum_wc_w[-w,w]$.

**Theorem 9 (blocks).** Let the parties be the cubic blocks of side $L$ of a torus
$(\mathbb Z_{ML})^{d}$, $M\ge3$.

1. The lattice of nearest-neighbour wires with capacities $a_i$ in direction $i$, blocked by
   $L$, is exactly the $L^{d-1}$-th tensor power of itself on the lattice of blocks, times
   local vectors.
2. For lattices of pairs $\mathcal H,\mathcal H'$ and $L\ge\max|w|_\infty$ the optimal rate
   between the blocked states satisfies
   $$R_L(\mathcal H\to\mathcal H')\ \xrightarrow[L\to\infty]{}\ \min_{1\le i\le d}
   \frac{h_{\mathcal H}(e_i)}{h_{\mathcal H'}(e_i)} .$$

*Proof.* (1) Wires inside a block are local. Between two adjacent blocks there are
$a_iL^{d-1}$ wires. (2) The number of wires crossing a hyperplane $x_i=\text{const}$ is
exactly $h(e_i)$ per unit area, so the rank across a slab of blocks bounded by two such
hyperplanes (thick enough that no wire jumps it) gives
$R_L\le h_{\mathcal H}(e_i)/h_{\mathcal H'}(e_i)$. Conversely, all but
$O(L^{d-2})$ of the source wires through a face of a block join the two blocks adjacent to
that face, and all but $O(L^{d-2})$ of the target wires do the same; route the remaining
target wires, which join blocks sharing a lower-dimensional face, along at most $d$ faces.
The loads and capacities per face are $h_{\mathcal H'}(e_i)L^{d-1}+O(L^{d-2})$ and
$h_{\mathcal H}(e_i)L^{d-1}-O(L^{d-2})$. $\square$

So in $d\ge2$ renormalization produces the tensor powers that Strassen's theory is about,
which it does not in $d=1$, where a blocked fixed point is unchanged. For blocks shaped as a
fundamental cell with face normals $n_1,\dots,n_d$ the same proof gives
$\min_ih_{\mathcal H}(n_i)/h_{\mathcal H'}(n_i)$. So the rates between lattices of pairs
at leading order are decided by the direction-dependent area-law coefficient. I expect,
and have not proved, that topological order does not appear at this order: a
$G$-injective PEPS is a restriction of the lattice of pairs, its cut ranks differ from
those of the pairs by a bounded factor per region, and what distinguishes it should sit in
an $O(1)$ correction, a second-order term of the theory that I have not developed.

**At the scale of single sites** the parties are the sites, all cuts and all routings
count, and the situation is that of finite graphs: the rate for pair networks is
$\min_F\ell_F(\mathcal H)/\ell_F(\mathcal H')$, which lies between the multicommodity-flow
value (minimum over all metrics) and the cut value (minimum over cut metrics). These agree
for at most four parties and differ on the Okamura–Seymour instance $K_{2,3}$, where
[Whe26] shows that the true rate is at least $\omega/(2(\omega-1))>3/4$. A lattice example
with the same structure: the source has wires along the four body diagonals $(\pm1,\pm1,
\pm1)$ of $\mathbb Z^{3}$, the target has wires along $(2,0,0),(0,2,0),(0,0,2)$. Routing
gives the rate $2/3$, certified by the $\ell^{\infty}$ norm; plane cuts allow $1$. I do not
know the rate (Problem 2).

## Open problems

1. **The bulk exponent.** On tori of bounded aspect ratio, is
   $W^{2}(D)\ge W^{2}(E_1)\oplus W^{2}(E_2)$ possible, translation-invariantly and uniformly
   in the size, with $D<E_1+E_2$? Equivalently: what is the least $\alpha$ such that
   $\sum_kE_k^{\alpha}\le D^{\alpha}$ is necessary? Cut ranks only give $\alpha\le4$ on the
   square lattice; Corollary 1 gives $\alpha=1$ but uses thin tori. The simplest case: is
   there a translation-invariant PEPS of bond dimension 3 for
   $\mathrm{GHZ}_2\otimes W^{2}(2)$ on all large square tori? Tensors whose bond
   values are functions of the physical values need $D\ge r$ for $\mathrm{GHZ}_r$ (a short
   argument with row-constant configurations), and the periodic version of the
   two-spanning-tree construction that gives $\mathrm{GHZ}_4$ with bond dimension 2 without
   translation invariance does not exist, because a connected periodic subgraph of the
   square lattice needs more than half of the edges. `ghz_peps_search.py` minimizes the
   infidelity with $\mathrm{GHZ}_r$ on the $3\times3$ and $3\times4$ tori over
   translation-invariant tensors with $D=2$: sixteen random starts for $r=3$ end at the
   value of an embedded $\mathrm{GHZ}_2$ or worse, and for $r=4$ at the value of a product
   state. The optimizer is trapped easily (it misses the known solution on two of three
   starts for $r=2$, and for $r=4$ it does not even find the embedded $\mathrm{GHZ}_2$), so
   this is weak evidence and no proof. The transfer-matrix argument that settles one
   dimension only gives $r\le D^{L_0}$ on tori with sides at least $L_0$.
2. **Flow–cut gaps on lattices.** Determine the rate from the body-diagonal lattice to the
   doubled cubic lattice in $\mathbb Z^{3}$, between $2/3$ and $1$. By the results of
   [Whe26] this is tied to the exponent of matrix multiplication.
3. **Symmetric matter.** Is the spectrum of $G$-symmetric MPS under symmetric
   translation-invariant restriction (up to sector amplitudes) again $[1,\infty]$, so that
   symmetry contributes only the finite-copy obstructions of Section 5? Burnside marks are
   not monotone (Section 5). Determine the rates between states of different cohomology
   classes.
4. **Probabilistic conversion.** With trace-nonincreasing maps the sectors carry weights
   $\rho_j$ (spectral radii of their transfer operators), and the candidates for spectral
   points are the partition functions $\sum_jD_j^{\alpha}\rho_j^{\beta}$. The conversion
   between two injective tensors of the same bond dimension then has a nontrivial exponent,
   which defines an asymmetric distance on injective MPS. Nothing is proved.
5. **Second order.** Define the theory in which leading-order wires are free, so that the
   topological entanglement entropy becomes a price.
6. **Removing the slack** $[2]^{o(n)}$ in Theorem 3 when the inequalities are strict.

## Status of the statements

| statement | status |
|---|---|
| Lemmas 1–2, Theorem 5, Theorem 6 | Proved here from [Str88] and [VC17]. Formalized: the restriction preorder, direct sums, the flattening rank as a spectral point, the wire and its triangle inequality (list below). The theorems themselves are not formalized. |
| Theorem 1 | Formalized without blocking and with exact equality of the states at every positive length: `MPTensor.tiRestricts_sectors_iff_packs`. The Lean proof of "only if" is different from the one printed here and more elementary: it uses no canonical form, only traces of words, nilpotency, and idempotents cut down to the source sectors. The version with blocking printed here follows from the same argument but is not formalized. |
| Lemma 3 | Proved here from the fundamental theorem of MPS, for multiplicity-free tensors. Not formalized. |
| Theorem 2 | Formalized: `BinPacking.packs_monotone_iff_exists_eq_zeta`. |
| Theorem 3 | Proved here by type counting and convex duality, at the level of exponents, with the bookkeeping described but not written out in full. Small cases checked by `check_packing.py`. Not formalized. |
| Theorem 4, Corollary 1 | Proved here from Theorems 1, 5, 6. |
| Theorem 7, Corollary 2 | Proved here; elementary. Item 2 takes the entropy lower bound as a hypothesis. Not formalized. |
| Theorem 8 | Proved here; two lines. For symmetric translation-invariant states the hypothesis is verified only for injective tensors and only up to sector amplitudes. |
| Theorem 9 | Proved here; the error terms are stated, not optimized. |
| Remarks on Euclidean prices | Conditional on [OAI26, Theorem 1.1], which I have not verified. |
| Topological order at second order, Problems 1–6 | Open. Burnside marks are shown not to be monotone. |

An independent referee pass (a separate agent with no access to my reasoning) checked the
statements by hand and with small numerical experiments. It found two false sentences, one
failing argument and several overclaims in the first draft; all are corrected in this
version. It found no error in Theorems 1, 2, 5, 6, 7, 8, 9(1) or Lemmas 1–3. Theorems 1 and 2 have
since been formalized. This is not a
substitute for refereeing by people.

**Lean declarations** (all build without `sorry`):

- `TNLean/Spectrum/Restriction/`: `Restricts` with `Restricts.refl`, `.trans`, `.tensor`,
  `.directSum`; `directSum`, `restricts_directSum_add` (an ordinary sum is a restriction of
  a direct sum); `Restricts.cutRank_le`, `cutRank_directSum`, `IsSpectralPoint`,
  `isSpectralPoint_cutRank`; `wire`, `restricts_tensor_wire`,
  `IsSpectralPoint.wire_le_mul` (triangle inequality of the wire metric),
  `cutRank_wire_of_mem_of_notMem`.
- `TNLean/Spectrum/BinPacking/`: `Packs` with `Packs.refl`, `.trans`, `.add`, `.mul`,
  `.pow`; `zeta`, `Packs.zeta_le`, `zeta_le_of_packs_pow`, `maxBin`, `Packs.maxBin_le`;
  `not_packs_five_pow_three_add_four_pow` (no stack of $[5]$ converts to $[3]+[4]$);
  `multiplicative_packing_monotone_iff_exists_rpow`, `packs_monotone_iff_exists_eq_zeta`.
- `TNLean/MPS/Stacking/`: `MPTensor.physMap`, `mpv_physMap`, `TIRestricts` (uniform
  translation-invariant restriction without blocking, on rings of positive length);
  `wire`, `sectors` (a superposition of wire rings on disjoint alphabets), `mpv_sectors`;
  `tiRestricts_sectors_of_assignment`, `tiRestricts_sectors_of_packs`;
  `exists_assignment_of_tiRestricts_sectors`, `tiRestricts_sectors_iff_packs`,
  `tiRestricts_wire_iff_le`.

## References

- [Str88] V. Strassen, *The asymptotic spectrum of tensors*, J. reine angew. Math. 384
  (1988).
- [VC17] P. Vrana, M. Christandl, *Entanglement distillation from
  Greenberger–Horne–Zeilinger shares*, Commun. Math. Phys. 352 (2017), arXiv:1603.03964.
- [CPSV17] J. I. Cirac, D. Pérez-García, N. Schuch, F. Verstraete, *Matrix product density
  operators: renormalization fixed points and boundary theories*, Ann. Phys. 378 (2017),
  arXiv:1606.00608 (basis of normal tensors and the fundamental theorem).
- [CLSWW24] M. Christandl, V. Lysikov, V. Steffan, A. H. Werner, F. Witteveen, *The resource
  theory of tensor networks*, Quantum 8, 1560 (2024), arXiv:2307.07394.
- [OAI26] OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, OpenAI Math
  Release, 24 November 2026 (AI-generated; github.com/openai/math).
- [Zho26] H. Zhou, *Asymptotic spectral geometry and the complexity of tensors*,
  arXiv:2611.38525.
- [Whe26] whetstone-math, *Stabilizer restrictions, operational postselection, and geometric
  obstructions in the asymptotic spectrum of tensors*, hexagon:2612.02354 (AI-generated,
  unrefereed).
- T. Fritz, *Abstract Vergleichsstellensätze for preordered semifields and semirings II*,
  arXiv:2112.05949 (the general theory for semirings with a power universal element, of
  which Theorem 3 is an explicit instance).
- A. K. Jensen, P. Vrana, *The asymptotic spectrum of LOCC transformations*,
  arXiv:1807.05130 (the model for Problem 4).
