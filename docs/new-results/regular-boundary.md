# Recovery, noise and entanglement within a regular boundary

Let $G$ be a **finite group** of order $q$, let $L_g|x\rangle=|gx\rangle$
on $\mathbb C[G]$, and take $b\ge2$ copies. Use the same left action at
every site. Our state and noise convention are

$$
P=\frac1q\sum_g L_g^{\otimes b},\qquad
\rho_b=\frac{P}{q^{b-1}},\qquad
\rho_b(v)=v\rho_b+(1-v)I/q^b,\qquad 0\le v\le1.
$$

The individual systems here are virtual registers. Even if a physical
reduced state is isometric to this one, a global isometry does not supply
independent local access to its registers. The conclusions require no
bulk phase identification, chiral invariant, Hall response, translation
symmetry along the boundary or length-dependent fusion rule.

## Results and comparison with previous work

* Every proper marginal is uniform. For any partition into $A,B,C$ with
  $A,C$ nonempty, conditional mutual information is $\log_2 q$ bits.
  The optimal error of recovering $BC$ by acting on $B$ is $1-1/q$ in
  half trace norm.
* The same two-register problem determines **every nontrivial grouped
  cut** at every length, including uniform noise. The complete negativity
  curve determines the irrep degrees with multiplicities at fixed $q$.
  Positive partial transpose (PPT) is equivalent to grouped separability.
* An abelian cover gives a sufficient criterion for **full** separability
  across individual sites. It is sharp for $S_3,D_4,Q_8$ and the central
  quotients of finite-field Heisenberg groups below.
* All permutation moments together are equivalent to element-order
  statistics at fixed $q$. Neither these moments nor the noise curve
  determines the other. The last section gives a formal counterexample
  even for the two diagnostics combined.

**Scope of the comparison.** [Schuch, Cirac and Pérez-García,
Theorem 6.9](https://arxiv.org/abs/1001.3807)
([local source, lines 2027–2071](../../Papers/1001.3807/paper_v3.tex#L2027-L2071))
treat a topologically trivial physical block of a $G$-isometric PEPS.
They give the flat rank and use a relative-coordinate change on bonds.
Here we start from the existing virtual `regularBoundaryDensity` and
apply the coordinate change separately inside each group of registers.
There is no assertion that a general $G$-injective PEPS has this density.

For the ideal maximally mixed invariant sector, the dual-irrep
decomposition and equality of entanglement of formation and distillation
are already in [Moharramipour et al., Section IV](https://arxiv.org/abs/2406.08542).
[Li et al., Appendix C](https://arxiv.org/abs/2406.08567) derive the
ideal singlet partial-transpose calculation. Their multiplicities for
the two sides here are $d_\lambda q^{|A|-1}$ and $d_\lambda q^{|A^c|-1}$.
The noisy grouped test reduces to the known isotropic-state mechanism
of [M. and P. Horodecki](https://arxiv.org/abs/quant-ph/9708015).
The general recovery result of [Fawzi and Renner](https://arxiv.org/abs/1410.0664)
bounds a fidelity error in terms of conditional mutual information.
Our trace-distance optimum follows directly from a single measurement.
The aim here is an exact calculation for regular boundaries, including
the noise, recovery, full-separability and diagnostic statements. We make
no priority claim.

## Marginals and recovery

Averaging a unitary action gives an orthogonal projector. Nonidentity
left translations have no fixed points, so $\operatorname{tr}P=q^{b-1}$.
The total entropy is $(b-1)\log_2 q$. Tracing out one site kills every
nonidentity summand. In particular $S(AB)+S(BC)-S(B)-S(ABC)=\log_2 q$,
even for empty $B$.

Write $\tau_X=I_X/\dim X$. Any channel $R:B\to BC$ sends the $AB$
marginal, with identity on $A$, to $\tau_A\otimes\sigma_{BC}$. The
invariant test accepts this state with probability

$$
\operatorname{tr}P(\tau_A\otimes\sigma_{BC})=1/q,
$$

since every term with $g\ne e$ has trace zero on $A$. It accepts $\rho_b$
with certainty. Measurement cannot increase trace distance. The resulting
lower bound $1-1/q$ is attained by discarding $B$ and preparing $\tau_{BC}$.
Indeed $\rho_b-I/q^b$ has positive part $(q-1)P/q^b$ and negative part
$(I-P)/q^b$. Both have trace $1-1/q$. This also handles $q=1$.

## Reduction and irrep flags

On each side independently use the basis permutation

$$
(x_1,\ldots,x_k)\longmapsto
(x_1,x_1^{-1}x_2,\ldots,x_1^{-1}x_k).
$$

It takes simultaneous left translation to $L_g\otimes I$. Each side
needs one reference site. After reordering tensor factors the state is
$\rho_2(v)$ tensored with a product of $b-2$ uniform registers. Hence
partial-transpose trace norms agree. Local preparation and discarding of
the spectators preserve the grouped separability test.

In unitary irrep bases $\mathbb C[G]=\bigoplus_\lambda V_\lambda\otimes
\mathbb C^{d_\lambda}$, where $d_\lambda=\dim V_\lambda$. The invariant
line in $V_\lambda^*\otimes V_\lambda$ is spanned by
$|\Omega_d\rangle=d^{-1/2}\sum_i|i^*\rangle|i\rangle$.
On a pair of different, nondual labels there is no invariant vector, by
Schur's lemma. Each surviving block of $\rho_2$ is thus

$$
q^{-1}|\Omega_d\rangle\langle\Omega_d|\otimes I_{d^2}
=\frac{d^2}{q}|\Omega_d\rangle\langle\Omega_d|\otimes\tau_d\otimes\tau_d.
$$

In ordinary bipartite LOCC with the registers on each side grouped,
the flags can be measured locally. Discarding the multiplicity factors
leaves a pure maximally entangled vector conditional on the flags. Pure
product decompositions of the multiplicity factors give the corresponding
formation upper bound. On many independent copies the measured dimensions
multiply. The law of large numbers for their logarithms and pure-state
conversion to a smaller maximally entangled state give the same distillation
lower bound. Using $E_D\le E_F$ gives

$$
E_F(\rho_b)=E_D(\rho_b)=\sum_\lambda (d_\lambda^2/q)\log_2 d_\lambda .
$$

This paragraph uses the standard operational results cited above. The
formal calculation ends at the projectors, flag weights and matrix
identities. It does not formalize asymptotic LOCC.

## Partial transpose and uniform noise

Use $\Gamma=T_A$ in the regular basis and put
$M=q^2\rho_2^\Gamma=\sum_g L_{g^{-1}}\otimes L_g$. Within matching
ordinary irrep labels of degree $d$ the operator $M$ is $q/d$ times
the irrep swap, repeated $d^2$ times. It vanishes on mismatches.
The following direct matrix argument also works with an algebraic
Wedderburn isomorphism, which need not preserve adjoints.

Let $E_{ij}$ be the regular action of a matrix unit in a fixed summand,
$Q=\sum_i E_{ii}$ and $F=\sum_{ij}E_{ij}\otimes E_{ji}$. The trace of
left multiplication by $a\in\mathbb C[G]$ is $q$ times its identity
coefficient. Applying this to $E_{ij}L_{g^{-1}}$ reads the coefficient
at $g$ of the matrix unit as $d/q$ times entry $(j,i)$ of the block of
$g^{-1}$. Expansion gives $M=\sum_\lambda(q/d_\lambda)F_\lambda$.
Now $F^2=Q\otimes Q$, and $F$ is Hermitian since it is proportional
to the compression of $M$ by the orthogonal projection $Q\otimes Q$.
Also $\operatorname{tr}F=d^3$ and $\operatorname{tr}F^2=d^4$. Undoing
the partial transpose transports the rank-one projector by
$e_{ij}\mapsto E_{ji}^{T}$ on the first factor and
$e_{ij}\mapsto E_{ij}$ on the second. Its image is $F^\Gamma/d$,
an orthogonal projector of trace $d^2$.

Consequently $q^2\rho_2(v)^\Gamma=(1-v)I+vM$ has the following spectrum.
Coincident eigenvalues have their multiplicities added.

| Value | Multiplicity |
| --- | --- |
| $1-v+vq/d$ | $(d^4+d^3)/2$ for each label |
| $1-v-vq/d$ | $(d^4-d^3)/2$ for each label |
| $1-v$ | $q^2-\sum_\lambda d_\lambda^4$ |

Negativity is the sum of absolute values of the negative eigenvalues
after normalization. With $[x]_+=\max(0,x)$ it is

$$
N(v)=\sum_\lambda \frac{d_\lambda^3(d_\lambda-1)}{2q^2}
  [vq/d_\lambda-(1-v)]_+,\qquad
N(1)=\tfrac12\left(\frac{\sum_\lambda d_\lambda^3}{q}-1\right).
$$

Logarithmic negativity is $\log_2(1+2N(v))$. If there is a nonlinear
label, PPT holds exactly up to $d_{\min}/(q+d_{\min})$ for the least
nonlinear degree. If all labels are linear, every visibility is PPT.
To invert the curve at fixed $q$, sample it at
$(d+1)/(q+d+1)$ for increasing integers $d\ge2$. Larger degrees make
zero contribution and degree $d$ has positive coefficient. Subtract
the already determined smaller terms and divide. The linear count is
$q$ minus the sum of the nonlinear squared degrees.

### Why PPT suffices across each grouped cut

On a nonlinear matching block put $t=vq/d$. For $t\le1-v$, the
unscaled transposed state is
$(1-v-t)Q\otimes Q+t(Q\otimes Q+F)$. For $d=1$, $F=Q\otimes Q$.
Mismatches are product projections with nonnegative weights. In
orthonormal coordinates $I+\mathrm{SWAP}$ is separable, for example
by averaging $|u,u\rangle\langle u,u|$ over unit vectors and scaling.
Partial transpose preserves positive product decompositions.

There is a subtlety in using algebraic matrix units for this step.
Put $T=\sum_{ij}E_{ij}E_{ij}^\dagger$ and $W(A)=\sum_{ij}A_{ij}E_{ij}$.
For $A\ge0$, $W(A)T=\sum_{ijk}A_{ij}E_{ik}E_{jk}^\dagger$ is positive
by a Gram factorization. Transporting the product expansion through
this positive map gives $(Q\otimes Q+F)(T\otimes T)$ separable.
The support of $T$ contains $Q$, since a vector annihilated by every
$E_{ij}^\dagger$ is annihilated by $Q$. Hermiticity of the product
gives commutation. Conjugate locally by the inverse square roots on the
supports to remove the weights. This proves grouped sufficiency without
assuming an algebra isomorphism is unitary.

## Full separability from an abelian cover

A grouped basis change can entangle different sites on one side. To
establish full separability we therefore work in the original site
factorization. Write $S_H=\sum_{g\in H}L_g^{\otimes b}$. If $H$ is
abelian, diagonalize its local action simultaneously. The product
characters show that both $S_H$ and $|H|I-S_H$ are sums of positive
products, since the sums of characters are either $0$ or $|H|$.

Suppose abelian subgroups $H_i$ count every element once except those
of an abelian subgroup $Z$, which occur $r+1$ times. The exact identity

$$
q^b\rho_b(v)=(1-v(1+r|Z|))I+
             v\sum_i S_{H_i}+vr(|Z|I-S_Z)
$$

proves full separability when $v\le 1/(1+r|Z|)$. Normalization of each
nonzero positive product turns a conic sum of trace one into a convex
combination of product density operators. This is a sufficient criterion
in general. Necessity follows in each of the next examples from the
grouped PPT bound.

| Group | Nonlinear degrees | $N(v)$ | Full separability | Two-site swap trace at $v=1$ |
| --- | --- | --- | --- | --- |
| $S_3$ (triangle symmetry) | $2$ | $[4v-1]_+/9$ | $v\le1/4$ | $2/3$ |
| $D_4$ (order eight) | $2$ | $[5v-1]_+/16$ | $v\le1/5$ | $3/4$ |
| $Q_8$ | $2$ | $[5v-1]_+/16$ | $v\le1/5$ | $1/4$ |
| $(\mathbb F_3^3,+)$ | none | $0$ | all $v$ | $1/27$ |
| $\mathrm{UT}_3(\mathbb F_3)$ | $3,3$ | $2[10v-1]_+/27$ | $v\le1/10$ | $1/27$ |

For the first three groups the class counts are $3,5,5$ respectively.
In each case $\sum_\lambda(d_\lambda^2-1)=3$, forcing one degree two.
The triangle rotations and three reflection subgroups overlap at the
identity. For $D_4=\langle r,s\mid r^4=s^2=1,srs=r^{-1}\rangle$ take
$\langle r\rangle,\langle r^2,s\rangle,\langle r^2,rs\rangle$.
For $Q_8$ use $\langle i\rangle,\langle j\rangle,\langle k\rangle$.
In both order-eight cases the common center has size two and $r$
in the cover formula is two. As a check the ideal unscaled partial
transpose for $D_4$ has eigenvalues $-4,0,4,8$ with multiplicities
$4,44,12,4$. Its first four traces of powers are $64,512,2560,20480$.

For independent site replacements $X\mapsto(1-p_i)X+
p_i\operatorname{tr}(X)I/q$, every nonidentity summand is multiplied
by $\prod_i(1-p_i)$ and the identity is unchanged. For example $D_4$
under identical replacements is NPT across every nontrivial cut iff
$p<1-5^{-1/b}$. This threshold concerns this particular virtual channel.

### Sharpness from central commutators

Suppose $q=pD^2$, $p=|Z|>1$, $D>1$, the cover excess is $r=D$, and
$Z$ is central and is exactly the **set** of commutators. No primality
is required here. The cover at $1/(1+pD)$ and the grouped PPT criterion
force each nonlinear degree to be at least $D$.

Here is a short degree argument that we can also use for the joint
counterexample. For an irrep $\lambda$ put

$
R_\lambda=\{g:\lambda(xgx^{-1}g^{-1})=I\text{ for every }x\in G\}.
$

These elements act by scalars by irreducibility. For $g$ outside this
set there is a conjugate of $g$ whose action is that of $g$ multiplied
by a scalar different from one, because commutators are central. The
trace at $g$ must vanish. Character orthogonality therefore reads
$|R_\lambda|d_\lambda^2=q$. The argument only needs that commutators
are central. Since $Z\subseteq R_\lambda$, all degrees are at most $D$.

More generally, for **any** central subgroup $H$, averaging the regular
character over $H$ gives

$
\sum_{\lambda:\lambda|_H=I} d_\lambda^2=q/|H|.
$

Indeed each block acts by a scalar character on $H$, so the average
selects those with trivial restriction. Exactly the linear labels are
trivial on all commutators. Taking $H=Z$ gives $D^2$ linear labels,
leaving $p-1$ of degree $D$. This determines the whole curve and forces
the full-separability threshold to be exactly $1/(1+pD)$.

**Explicit family.** Let $K$ be a finite field, $A$ a nontrivial finite
abelian group, and $\varphi:K\to A$ an additive surjection. On
$K^2\times A$ use the product

$$
(x,y,z)(u,w,t)=(x+u,y+w,z+t+\varphi(xw)).
$$

Bilinearity gives associativity and the commutator has central coordinate
$\varphi(xw-uy)$. Every central-axis element is obtained by taking
$x=1,y=u=0$. The $|K|+1$ lines through zero lift to abelian subgroups.
The hypotheses hold with $D=|K|$ and $p=|A|$. The identity map gives
the usual upper unitriangular group. In odd characteristic $\ell$ the
$\ell$th power is trivial because the central correction is
$\binom{\ell}{2}\varphi(xy)$.

For $K=\mathbb F_{\ell^m}$ and any nonzero linear functional to
$\mathbb F_\ell$, this is the exponent-$\ell$ extraspecial family for
odd primes $\ell$. Indeed any nonzero $(x,y)$ gives a surjective
determinant pairing onto $K$, so the center and derived subgroup are
the central axis of order $\ell$. The quotient is elementary abelian
and the Frattini subgroup is the same axis. The threshold is
$1/(1+\ell^{m+1})$. The identification as extraspecial uses the usual
Frattini formula for a finite prime-power group. The Lean theorem takes
the displayed explicit group law and additive surjection directly.

## The square group under local Fourier flags

This section gives an alternative paper derivation and the scope of
the helper protocol. It is independent of the formal cover proof.

For $D_4$, a local register is a sum of four linear characters and two
copies of the degree-two representation. Use reflection generators
represented by $X,Z$ in the two-dimensional factor. Call that flag active.
The central half-turn acts as $-I$ on it and $+1$ on the characters.
For a fixed pattern of $m>0$ active sites, summing over the half-turn
kills odd $m$. For even $m$, fix the character labels, let $a,c$ be
their respective product signs on the two generators and discard the
inert multiplicities. The normalized state is

$$
2^{-m}\!\left(I+aX^{\otimes m}+cZ^{\otimes m}
                +ac(-1)^{m/2}Y^{\otimes m}\right).
$$

Indeed $XZ=-iY$ and the group sum pairs each representative with its
central translate. The $m=2$ state is Bell, $m=4$ is the
[Smolin state](https://arxiv.org/abs/quant-ph/0001001) up to local signs,
and larger even cases are [generalized Smolin states](https://arxiv.org/abs/quant-ph/0411142).
The separability test for these three correlations appears already in
[Sperling and Walmsley, Eq. (47)](https://arxiv.org/abs/1803.04747).

Under uniform noise the two local flag subspaces each have dimension
four, hence each pattern has probability $2^{-b}$ at $v=0$. For $m>0$
only the identity and half-turn contribute to the trace, so the ideal
probability of each even pattern is $2^{1-b}$. For $m=0$ the product
character must be trivial, which happens for one quarter of character
assignments and gives the same total probability. Thus at general $v$
each pattern has probability $(1+v)2^{-b}$ for even $m$ and
$(1-v)2^{-b}$ for odd $m$. For positive even $m$ the correlations have
common visibility $w=2v/(1+v)$. Empty and odd active patterns have
separable conditional states whenever their probability is nonzero.
For $b=4$ the empty pattern, the six pairs and the full pattern each
have ideal probability $1/8$.

For $w\le1/3$ mix the three states $2^{-m}(I\pm\sigma^{\otimes m})$
with weights $w$ and add uniform weight $1-3w$. Each parity state is
diagonal in a product basis. For $w>1/3$ a two-active pattern with
one active target on each side gives an NPT Bell mixture. This recovers
$v=1/5$ exactly. At $v=1$ one has negativity $1/4$ and grouped
entanglement $1/2$ ebit.

**Single-copy helpers.** Flags can be read locally without disturbing
the block diagonal state. With at least two other active sites, a fixed
branch of separate-site helper operations gives a product effect. Write
the normalized qubit effects using Bloch vectors $r_h$. Then

$$
\sum_{j=x,y,z}\left|\prod_h r_{hj}\right|
\le\sum_j|r_{1j}r_{2j}|\le1 .
$$

The first inequality uses the remaining component bounds, and the second
is Cauchy–Schwarz. The target state is Bell diagonal with sum of absolute
correlations at most $w$, hence separable by the parity decomposition.
Coarse graining preserves separability. With only the two targets active,
the ideal Bell success probability is $2^{1-b}$. For $v<1$ that event has
probability $(1+v)2^{-b}$ and gives a noisy block. Joint helpers can
instead pair the remaining active sites and measure each pair in a Bell
basis to obtain both signs. The ideal probability of both targets active
is $1/4$ for $b\ge3$ and $1/2$ for $b=2$. This argument concerns helper
effects on one copy and does not bound unrestricted multi-copy protocols.

## Permutations and a joint counterexample

If $\pi$ has $c$ cycles of lengths $\ell_j$ (including fixed sites),
a basis configuration fixed by $L_g^{\otimes b}P_\pi$ propagates from one
free label around each cycle. Closure requires $g^{\ell_j}=e$ for every
$j$. With $h=\gcd_j\ell_j$ the trace is

$$
\operatorname{tr}(\rho_b P_\pi)=q^{c-b}|\{g:g^h=e\}|.
$$

A full cycle reads the power count at its length. Power counts at all
lengths determine the numbers of elements of each order by subtracting
the contributions of proper divisors, starting with the identity.
Thus the two order-eight examples have equal noise curves but different
swap traces. The order-27 examples have equal traces at every length
and permutation but different curves.

### Failure even with both diagnostics

The following construction has both a formal proof and a finite arithmetic
check. It is an instance of the classical classification problem for
pairs of alternating forms. Compare [Brooksbank, Maglione and Wilson on
genus-two groups](https://joshmaglione.com/papers/Genus2.pdf).
The elementary rank obstruction below only needs one implication of
the isomorphism criterion.

For odd prime $p$, choose $2\le k\le p+1$ distinct lines in
$W=\mathbb F_p^2$, with nonzero representatives $w_i$. On
$V=\mathbb F_p^{2k}$, with coordinates $(x_i,y_i)$, put

$$
B(u,u')=\sum_i(x_i y_i'-y_i x_i')w_i,\qquad
(u,z)(u',z')=(u+u',z+z'+B(u,u')/2).
$$

Bilinearity gives associativity, alternation gives inverse $(-u,-z)$
and exponent $p$, and the commutator is $B$. Each nonzero $u$ pairs
nontrivially with a vector on one coordinate pair. Two independent
$w_i$ span $W$. Thus the center and derived subgroup are both $W$.
All these groups have order $p^{2k+2}$ and identical permutation traces.

For the formal calculation, use the equivalent upper triangular cocycle
$\sum_i x_i y_i' w_i$. The isomorphism from the alternating presentation
adds $\frac12\sum_i x_i y_i w_i$ to the central coordinate. The proof
uses the ring of $k$-tuples in the Heisenberg group law, with
$\varphi(t)=\sum_i t_i w_i$.

Call a line inactive for a representation if it acts trivially. For
$g=(u,z)$ the image of $x\mapsto xgx^{-1}g^{-1}$ is the sum of those
lines on which $u$ has a nonzero pair, by the determinant formula.
Consequently if $s$ lines are inactive then $|R_\lambda|=p^{2s+2}$
and $d_\lambda=p^{k-s}$. Use weights $d_\lambda^2/q$. Each line is
inactive with probability $1/p$, and all lines are inactive with
probability $1/p^2$ since any two span the plane. The expected number
of inactive lines is $k/p$. The only possibilities for $s$ are $0,1,k$,
so the probability of $s=1$ is $k/p-k/p^2$. These weights determine the
degree counts. The Lean proof gives the weighted sum for any function
of the degree and works over arbitrary finite fields.

**Independent character calculation.** Fix a primitive $p$th root of unity $\zeta$. Projecting the complex group
algebra onto central character $z\mapsto\zeta^{\lambda(z)}$ gives a
basis $U_u$ indexed by $V$ with multiplication factor
$\zeta^{\lambda(B(u,u'))/2}$. Indeed the central Fourier projections
have disjoint summands and the translates of each by the coset
representatives have disjoint support. The algebra factors over the
coordinate pairs. A pair with $\lambda(w_i)=0$ contributes an ordinary
abelian group algebra with $p^2$ one-dimensional summands. For any
other pair the two coordinate generators have $p$th power one and
commute up to the primitive root $\zeta^{\lambda(w_i)}$. The diagonal
clock and cyclic shift matrices satisfy these relations. Their $p^2$
ordered products are independent by their distinct shifted diagonals
and Fourier independence along each diagonal, so this factor is
$M_p(\mathbb C)$. With $r$ active pairs the character gives
$p^{2k-2r}$ copies of degree $p^r$.

A nonzero functional annihilates at most one chosen line, and each
chosen line has $p-1$ nonzero annihilators. Including the zero functional
gives the following counts, independent of the configuration.

| Degree | Multiplicity |
| --- | --- |
| $1$ | $p^{2k}$ |
| $p^{k-1}$ | $k(p-1)p^2$ |
| $p^k$ | $p^2-1-k(p-1)$ |

An isomorphism induces linear maps on the characteristic center and
the quotient carrying one commutator form to the other. The rank of
$\lambda B$ is $2r$, so the induced dual map carries the set of deficient
projective functionals to the other such set. Taking kernels, the chosen
line sets must be projectively equivalent.

Take $p=7,k=4$, with slope $a$ represented by $(a,1)$ and infinity by
$(1,0)$. For the sets $\{\infty,0,1,2\}$ and $\{\infty,0,1,3\}$ the
cross-ratio orbits are $\{2,4,6\}$ and $\{3,5\}$, obtained by iterating
$x\mapsto1-x$ and $x\mapsto1/x$. They are disjoint. In Lean, the image of a single-pair commutator
subgroup has to contain a target line, and hence equals it by cardinality.
The first two images can be normalized to $w_i',c w_j'$ with $i\ne j$
and $c\ne0$. Checking the $4\cdot4\cdot7$ possible triples shows
that their sum and twice the first plus the second cannot both be on
target lines. This small check uses kernel reduction. The checker also
enumerates all $2016$ invertible two-by-two matrices and finds $42$
sets in the orbit of the first, none equal to the second. Both groups
have order $282475249$. Among the $49$ functionals, ranks $0,6,8$
occur $1,24,24$ times. The degrees $1,343,2401$ have multiplicities
$5764801,1176,24$, respectively. The curves and all permutation traces
therefore agree for these nonisomorphic groups. A marked commutator
pencil contains more information. No physical measurement of this
additional structure is assumed.

## Reproduction and formal scope

The [Lean modules](../../TNLean/PEPS/Injectivity/Boundary/) have prefix
`RegularBoundary` and namespace `TNLean.PEPS.RegularBoundary`.
The original `regularBoundaryDensity n` has $n+1$ sites.
A grouped split is an equivalence with a sum of two nonempty finite
index types. The three-party statements use arbitrary finite site types.
The [blueprint section](../../blueprint/src/chapter/ch24_peps_regular_correlations.tex)
links the statements to individual declarations.

| Modules | What is proved |
| --- | --- |
| `Marginals`, `Recovery` | Proper reductions, conditional mutual information in bits, trace-distance lower bound and attaining channel |
| `Cut`, `Flags`, `Swap`, `Spectrum`, `Negativity` | Noisy reduction, irrep projector and flags, spectral traces for arbitrary real test functions, exact negativity and PPT |
| `Product`, `Symmetric`, `Separable`, `Degrees` | Grouped equivalence and identification of the degree counts |
| `Full`, `Cover`, `Threshold`, `SmallGroups`, `Replacement` | Product cone, cover bound, three sharp small-group tests, independent replacement |
| `Radical`, `Central`, `Spread`, `Heisenberg`, `Prime` | Central counts, sharp spread theorem, explicit central quotients, odd-characteristic comparison, order-27 curve |
| `Moments`, `Cyclic` | Arbitrary permutations, cyclic power counts and the two swap values |
| `Pencil`, `PencilDegree`, `PencilCurve`, `PencilIsomorphism`, `Counterexample` | Degrees of the line family, isomorphism obstruction and `Pencil.joint_counterexample` |

The operational entanglement rates, local square-group helper analysis
and alternative clock-and-shift argument are paper arguments. The code
below checks the finite spectra and projective calculation independently.

```bash
scripts/lake_build_locked.sh TNLean.PEPS.Injectivity.Boundary.RegularBoundary{Counterexample,Cyclic,Degrees,Recovery,Replacement,Flags}
scripts/check_policies.sh
python3 scripts/blueprint_decls.py
python3 scripts/check_regular_boundary.py
```

The [Python checker](../../scripts/check_regular_boundary.py) uses only
integer arithmetic and exact fractions. It builds the convolution kernel
$\sum_g(g^{-1},g)$ in $\mathbb Z[G\times G]$ for the five small groups.
Multiplication by the polynomial with the proposed distinct roots
annihilates the kernel. A regular trace is $q^2$ times the identity
coefficient. The trace moments including dimension determine the
multiplicities by the Vandermonde system. No dense matrix is needed.
