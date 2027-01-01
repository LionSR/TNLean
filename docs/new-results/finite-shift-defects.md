# Which defect information survives in the bulk?

This appendix to [the inverse theorem](finite-shift-spectra.md)
spells out the comparison class, the symmetry family and the role of
the extra energy measurement. Write $e(t)=\exp(2\pi i t)$.

## Scope of the characterization

Chatterjee, Ji and Wen (CJW) [§III,
(26)–(28)](https://arxiv.org/pdf/2212.14432#page=13) vary a
decomposition into a bulk topological order, a gapped boundary and an
anomalous gapless boundary. In their word “largely” there is no
unqualified reconstruction theorem. We specify which boundary data and which notion of agreement we use. A [second argument](finite-shift-recognition.md) finds the
shift subfamily intrinsically from invertible lines.

* Our comparison of local theories preserves the two stress tensors
  and the full vacuum operator products. This implies agreement of
  continuum correlations. The [weaker comparison](finite-shift-chiral.md)
  keeps a common algebra of invariant fields.
* Fix a maximal abelian set of left and right currents. Allow all
  finite unitary fusion categories of internal topological lines
  transmitting these currents pointwise and satisfying the tests
  below. Take the bulk to be the Drinfeld centre with its canonical
  electric boundary. Compare the family and the condensations from
  subgroup inclusions. We forget the energies of the gapless boundary
  until we explicitly restore the measured minima.

The real charge space is $V=L\otimes\mathbb R$. The chiral energy
matrices $(H\pm B)/2$ are positive semidefinite of rank $d$ each, since
$J=H^{-1}B$ is an energy-orthogonal involution with balanced signature.
Unimodularity gives $\det H=1$. In an integral hyperbolic basis the
upper left block of $H$ is $G^{-1}$ and the upper right block is
$-G^{-1}\Theta$. The relation $HB^{-1}H=B$ makes $\Theta$ skew and
fixes the remaining block to $G+\Theta^T G^{-1}\Theta$. This gives the
[lattice regulator](finite-shift-lattice.md). Rational $H$ gives
rational chiral subspaces, hence full-rank left and right chiral
sublattices. Their direct sum has finite index in $L$, giving the
rational lattice theories in our class.

## The current test

Use a compact torus theory with one left-right Heisenberg Fock summand
per $x\in L$. Thus a line $X$ transmitting the modes acts by a scalar
$c_X(x)$ on each summand. Require that these operators respect fusion,
direct sum and adjoints. They are bounded because the values on each
simple label are eigenvalues of its fixed finite fusion matrix.
For the spatial seam allow a discrete sum of Fock spaces over real
charges $y\in V$ with multiplicities $m_X(y)\in\mathbb N$. A charge
absent from the sum has multiplicity zero. Require convergence at a
slightly higher temperature than the square torus, for instance
$\sum_y m_X(y)e^{-(\pi-\delta)Q(y)}<\infty$ for some $0<\delta<\pi$.
The vacuum sewing rule is $m_{X^*\otimes Y}(0)=\dim\operatorname{Hom}(X,Y)$.
It identifies zero-weight states with topological junctions.

Require exchange of the two cycles with independent current sources.
For the one-seam square torus this means the following equality for
every real $u$, after removing common oscillator factors.

$$
 F_X(u)=\sum_{x\in L}c_X(x)e^{-\pi Q(x-u)}
       =\sum_y m_X(y)e^{-\pi Q(y)}e(B(y,u)).
$$

The first sum is the temporal insertion with the Gaussian completed
to a square. On the second side the sources pair with the spatial
twist charges via $B$. Both are entire in $u$, using the bilinear
continuation of $Q$ and the assumed convergence. For the usual
source transformation without a seam see Dyer, Fitzpatrick and Xin
[(1.2)](https://arxiv.org/pdf/1709.01533#page=3). We impose this
seam version as a test.

**One imaginary translation determines the seam.** For $\lambda\in L$,
the first sum at $u+iJ\lambda$ is
$e^{\pi Q(\lambda)}e(-B(\lambda,u))F_X(u)$, since $B(L,L)$ is integral.
Apply the same shift to the second sum and complete the square. The
Fourier transforms of the measures with weights $m_X(y-\lambda)e^{-\pi Q(y)}$
and $m_X(y)e^{-\pi Q(y)}$ agree. Therefore $m_X(y-\lambda)=m_X(y)$.
There are only finitely many occupied classes modulo $L$, by integrality
and convergence on a compact fundamental domain. Poisson summation gives

$$
 \sum_{y\in L+a} e^{-\pi Q(y)}e(B(y,u))
  =\sum_{x\in L}e(B(a,x)) e^{-\pi Q(x-u)}.
$$

The Gaussian translates on the right have unique coefficients. Substitute
$u=iJv$, remove the common Gaussian and use uniqueness of Fourier series.
Thus $c_X(x)=\sum_a m_X(a)e(B(a,x))$. Products multiply these functions
and the adjoint takes the complex conjugate. The vacuum sewing test gives

$$
 \dim\operatorname{Hom}(X,Y)=m_{X^*\otimes Y}(0)=\sum_a m_X(a)m_Y(a).
$$

So each simple defect is one shift, distinct simples give distinct shifts,
and their labels form a finite subgroup $G$ of $L_{\mathbb R}/L$. This
excludes hidden multiplicity and noninvertible simples under the test.

**Resolve the centre.** With two defects the same exchange has, up to a
nonzero junction phase independent of $u$, the form

$$
 \sum_{x\in L+a} c_{a,b}(x)e^{-\pi Q(x-u)}
   =\kappa_{a,b}\sum_{y\in L+b}c_{b,-a}(y)e^{-\pi Q(y)}e(B(y,u)).
$$

Translate by a real $\lambda\in L$. The right side gains $e(B(b,\lambda))$.
Uniqueness on the left forces
$c_{a,b}(x+\lambda)=e(B(b,\lambda))c_{a,b}(x)$. Time insertions in
each flux therefore resolve exactly the cosets of
$K=\{x\in L:B(x,G)=0\bmod 1\}$ in $L+a$. The preimage of $G$ in $V$ is $K^*$ by duality.
Each charge ground space is one dimensional. The projective action of
the centralizer on it trivializes the slant cocycle. All simple centre
labels are therefore one dimensional. All occur, since $L/K=\widehat G$.

Here we require the usual action of time insertions in a flux
sector, with the projective multiplier of the corresponding twisted
double. In particular these operators are invertible and preserve each
charge ground line. For the character description see Mignard and
Schauenburg [§§3–4](https://arxiv.org/pdf/1708.02796#page=6).

Current-preserving boson defects and their composition are studied
in Fuchs, Gaberdiel, Runkel and Schweigert [§6.2, (6.20)](https://arxiv.org/pdf/0705.3129#page=26)
and Bachas, Brunner and Roggenkamp [§6, (137)](https://arxiv.org/pdf/1205.4647#page=50).
For the shifted charge coset see Israël, Melnikov and Proto
[(3.9)–(3.10)](https://arxiv.org/pdf/2502.18453#page=8).
The argument above specifies sufficient partition-function and
junction tests for this comparison. It does not assume a classification
of all Virasoro-preserving lines.

## Cycle exchange and shear

Here $K^*$ denotes the integral dual with respect to $B$. Set

$$
 D=K^*/K,\qquad q(x+K)=s(x)\bmod1,\qquad E=L/K,\qquad G=D/E.
$$

The group $E$ is isotropic and $E^\perp=E$ since $L$ is unimodular.
The pairing between $G$ and $E$ is perfect. Put $z=\exp(2\pi i\tau)$,
and include both Heisenberg oscillator factors in the sector series

$$
 \Theta_x(\tau)=\frac{1}{|\eta(\tau)|^{2d}}
 \sum_{u\in K+x} z^{(Q(u)+2s(u))/4}\,
                    \bar z^{(Q(u)-2s(u))/4}.
$$

At nonzero current sources include the corresponding charge
characters. Use the same source transformation on every component
and remove the common automorphy factor. Poisson summation gives

$$
 S\Theta_x=\frac1{\sqrt{|D|}}\sum_{y\in D} e(-B(x,y))\Theta_y,\qquad
 T\Theta_x=e(q(x))\Theta_x.
$$

Indeed the real left and right Gaussians transform independently,
the eta functions cancel their weights, and the lattice dual is
$K^*$. See Ashwinkumar, Kidambi, Leedom and Yamazaki
[(2.31)](https://arxiv.org/pdf/2311.00699#page=8) for the theta
transformation. Here the two signatures are equal.

Choose lifts $a,b\in K^*$ of two shifts in $G$. In a convenient
junction convention take
$$
 Z_{a,b}=\sum_{x\in(L+a)/K} e(B(b,x))\,\Theta_x ,\qquad
 \Theta_x=\frac1{|G|}\sum_{b\bmod L}e(-B(b,x))Z_{a,b}
 \quad(x\in(L+a)/K).
$$

The inverse follows by character orthogonality on $E$. The same sum
in the cycle exchange forces the transformed flux to be $b$. Expanding
$s(x)$ about $a$ gives the shear. In this convention

$$
 SZ_{a,b}=e(B(a,b))Z_{b,-a},\qquad
 TZ_{a,b}=e(-s(a))Z_{a,b+a}.
$$

Changing a temporal lift by $\ell\in L$ multiplies $Z_{a,b}$ by
$e(B(\ell,a))$. Preserve this factor when reducing $b+a$. At level
$n$ the lifts are integral labels divided by $n$, and $T^n$ on the
whole flux has phase $e(s(na)/n)$.

The current sources give disjoint Fourier supports for different
$\Theta_x$. For the categorical interpretation assume modular
covariance of the resolved sectors in the simple-centre basis, with
the specified orientation. Independence then identifies the centre
matrices. The sectors are already known to be one-dimensional as
centre labels. Their mutual braiding is perfect, so the rows determine
their fusion by multiplication. The twists give $q$, and pointed
braided categories are classified by their quadratic groups. See
Davydov, Müger, Nikshych and Ostrik [§5.3](https://arxiv.org/pdf/1009.2117#page=24).
The electric boundary is the regular sum over $E$ with its commutative
algebra structure. The choice of multiplication is unique up to
isomorphism here. The ratio of two choices is a symmetric cocycle,
which splits because the circle group is divisible.

For the [microscopic shifts](finite-shift-lattice.md#the-entire-centre-from-one-open-end)
there is a second proof directly from the two open endpoints. It
calculates the associator, the characters and their braiding without
assuming modular covariance of a proposed categorical model.

## The family and its condensations

Every finite subgroup of shifts occurs. Choose a common denominator
$n$ for its elements and restrict the level-$n$ action. The temporal
operator is a product of current rotations. A spatial cut translates
the charge lattice by the shift, as is also seen by taking a vertex
around the cut. Oscillators pass through unchanged. The formulas above
give cycle exchange and the vacuum sewing rule follows by counting the
zero charge in a coset. The [lattice construction](finite-shift-lattice.md)
implements these rotations and computes their junctions.

For $K\subset K'\subset L$ the smaller shift group corresponds to
$K'$. Condense $H_0=K'/K$ in $D$. The surviving group and boundary are

$$
 H_0^\perp/H_0=(K')^*/K',\qquad E/H_0=L/K'.
$$

Indeed the elements pairing trivially with $K'$ are exactly $(K')^*/K$.
This is the isotropic reduction in the pointed setting. The
construction depends on $(L,B)$ alone. This signed lattice is always
the orthogonal sum of $d$ hyperbolic planes. Hence **the whole
collection of shift bulks, electric boundaries and these condensations
is independent of the energy metric**. The levels $n!L$ are cofinal
and their bulk total quantum dimensions $(n!)^{2d}$ are unbounded.

Thus the undecorated family fails even the
[common invariant field test](finite-shift-chiral.md), for instance
at squared radii $2$ and $3$. The [reflection argument](finite-shift-reflections.md)
extends the counterexample to every finite group of effective
invertible symmetries of those circles. The separate
[circle theorem](circle-defect-classification.md) allows
noninvertible lines that need only preserve the stress tensors,
with mixed cycle exchange and vacuum sewing.

### The full marked bulk behind the phase

Take $K=nL$. Then $D=K^*/K=L/n^2L$ (represent $x/n$ by $x$),
$q([x])=s(x)/n^2\bmod 1$, with electric subgroup $E=nL/n^2L$.
The quotient flux group is $A=D/E=L/nL$. For any lift $d$ of flux
$a$, $t(a)=e(nq(d))$. This requires no splitting of the quotient.

**A matching of these phases is equivalent to an isometry of the
marked finite quadratic groups over that flux matching.** To see the
converse, lift an additive flux isomorphism to an integral linear map
$F:L\to L'$ on a basis. The discrepancy
$u(x)=(s(x)-s'(Fx))/n$ is an integral quadratic form. Choose an integral
bilinear form $C$ with $C(x,x)=u(x)$, putting the cross terms above the
diagonal. Since $B$ is unimodular there is an integral linear $w$ with
$B(wx,y)=C(x,y)$. Set $G=F(1+nw)$. Then

$$
 s'(Gx)=s'(Fx)+nB'(Fwx,Fx)+n^2s'(Fwx)
       \equiv s'(Fx)+nB(wx,x)=s(x)\pmod{n^2}.
$$

The middle congruence uses polarization modulo $n$. As $G$ is invertible
modulo $n$, it is invertible modulo $n^2$. It acts by the given
isomorphism on the quotient and, after multiplication by $n$, on the
electric subgroup. This also works for even $n$. The lift may have
choices. Only the lift to the actual energy lattice in the classification
theorem is asserted to be unique.


For example, in one hyperbolic plane the bulk automorphism
$(m,w)\mapsto((1+n)m,(1-n)w)$ modulo $n^2$ fixes every flux and
preserves the spin. It differs from the identity for $n>1$.
Its existence causes no ambiguity in the lifted integral energy
isometry at $n\ge3$.

## Local operators

The comparison fixes both stress tensors. It is stronger than agreement
of critical exponents. In the standard torus theory the chiral momenta
are $p_{L,R}=(G^{-1/2}(m-\Theta w)\pm G^{1/2}w)/\sqrt2$.
Their Gram matrices are $(H\pm B)/2$. The two leading powers in the
product of charges $x,y$ are
$(\operatorname{polar}Q(x,y)\pm2 B(x,y))/4$.
Putting $y=x$ recovers both $Q(x)$ and $s(x)$.

An integral bilinear refinement $C(x,x)=s(x)$ gives the sign
$(-1)^{C(x,y)}$. It has the correct commutator because
$C(x,y)+C(y,x)=B(x,y)$. For two choices $C,D$ the difference is
alternating, hence $C-D=U-U^T$ for a strictly upper triangular
integer matrix in an ordered basis. Since subtraction is addition
modulo two, the signs differ by the rephasing
$V_x\mapsto(-1)^{U(x,x)}V_x$. More generally the ratio of any two
normalized unitary cocycles with this commutator gives an abelian
extension of $L$ by the circle. Choosing commuting lifts of a basis
splits the extension, giving the rephasing. Thus the quadratic forms
align the vertices and the two real chiral frames. Wick contractions
of the currents with these vertices then align all descendant products.

Conversely, the weight-one holomorphic algebra is compact reductive in
its unitary real form. The current subspace is a Cartan. Indeed, any
other weight-one state with vanishing right momentum is a root vector
of nonzero left momentum, so it does not centralize these currents.
The zero-charge weight-one states are precisely the currents. The
same argument applies on the right. The compact inner groups act on
the full theory by the zero modes, which are derivations and preserve
each finite-dimensional energy space. By conjugacy of maximal tori,
an oriented identification can be composed with such symmetries to
align both Cartans. Joint charge eigenvalues are then matched by a
linear map respecting addition. The lowest weights in each Fock space
recover the two forms.

This argument is for the standard toroidal theory generated by those
vertices and currents. See Moriwaki
[§6.3](https://arxiv.org/pdf/2007.07327#page=56) for the full
vertex construction and Singh and Sinha
[Theorem 5.4](https://arxiv.org/pdf/2312.16296#page=67) for a related
isomorphism result. The converse here uses the explicit current algebra
argument. It does not assume their conjectural general moduli-space
statement.


The argument also applies to a finite-index sublattice of charges
with the same oscillators. It need not be self-dual. In particular,
the current algebra of the invariant fields still contains the
original Cartans and the allowed vertices still span the real
momentum spaces.

## Why the same labels are essential

Write $U=E_8\oplus E_8$ and $V=D_{16}^{+}$. Their rank-16 even
unimodular theta functions agree, while their weight-one current
algebras differ. This classical observation is discussed by Gaberdiel
and Volpato [§3](https://arxiv.org/pdf/0903.4107#page=9).
For an elementary verification put
$D_j=\{a\in\mathbb Z^j:\sum_i a_i\text{ even}\}$ and
$D_j^+=D_j\cup(D_j+\tfrac12\mathbf1)$ for $j=8,16$.
Then $E_8=D_8^+$ and the theta function of $D_j^+$ is
$(\vartheta_2^j+\vartheta_3^j+\vartheta_4^j)/2$. Squaring the
$j=8$ formula gives the $j=16$ formula by Jacobi's identity
$\vartheta_3^4=\vartheta_2^4+\vartheta_4^4$.
Here we vary the spin at **fixed energy lattice**.

Take one copy each of $U,V$ and a two-boson theory $C$ specified below.
Keep the energy $H=U\oplus V\oplus H_C$. Give the first two blocks of
the spin pairing opposite signs and then exchange those signs.

| Theory | Holomorphic block | Antiholomorphic block | Unchanged factor |
| --- | --- | --- | --- |
| I | $U$ | $V$ | $C$ |
| II | $V$ | $U$ | $C$ |

The two spin pairings are even unimodular of signature $(18,18)$ and
each is compatible with $H$. They define rational torus CFTs.
The following tests agree.

1. **The ordinary partition functions for every complex modulus.**
   The two holomorphic factors have identical characters, including
   the oscillator denominator. The factor $C$ is unchanged.
2. **All ungraded energies of every spatial shift**, under the identity
   on the positive charge lattice. A twist $a$ replaces $L$ by $L+a$.
   The energy on that coset and oscillator multiplicities depend only
   on $H$. Here we use imaginary modulus with no temporal insertion.
3. **The full marked level-two bulk**, under that same flux matching.
   The spins agree modulo two. The integral lift above supplies the
   coherent bulk isometry.
4. **The whole family of shift bulks, electric boundaries, subgroup
   condensations and both chiral flags**, under another coherent
   matching. The positive lattices $U,V$ have the same signature
   and trivial discriminant. Thus they are isometric over
   $\mathbb Z_p$ for every prime $p$ by the genus criterion
   [Definition 2.1](https://arxiv.org/pdf/2410.18166#page=12).
   Exchange the two blocks with such an isometry and its inverse,
   leaving $C$ fixed. Apply the [local comparison](finite-shift-chiral.md#keeping-every-chiral-mark).
   In particular the block exchange has determinant one at every prime.

The left semisimple current algebra is $E_8\oplus E_8$ in I and
$D_{16}$ in II. The simple poles of the current products give
different Lie brackets. For a root in $U$, both energy entries are $2$ and the
order-three phases are conjugate primitive cube roots. This rules out
the identity matching. The classification theorem rules out **every**
joint matching. We do not claim that all spin-resolved twisted traces
agree.

### A small factor that prevents an overall reversal

With $G,\Theta$ as in the [lattice experiment](finite-shift-lattice.md),
choose

$$
 G=\begin{pmatrix}2&1/2\\1/2&3\end{pmatrix},\qquad
 \Theta=\begin{pmatrix}0&1/3\\-1/3&0\end{pmatrix},\qquad
 414 H_C =
 \begin{pmatrix}
 216&-36&-12&-72\\
 -36&144&48&12\\
 -12&48&844&211\\
 -72&12&211&1266
 \end{pmatrix}.
$$

Each diagonal value of $414 H_C$ is represented only by its two signed
coordinate vectors. The value $828$ is absent. To verify, use
$x_i^2\le(H_C^{-1})_{ii}Q_C(x)$ up to $Q_C(x)=1266/414$.
This leaves $|x_i|\le (2,3,1,1)_i$, just $315$ vectors.
All off-diagonal entries are nonzero, so the only energy isometries
are $\pm1$, neither of which reverses $B_C$.

Every chiral root in the two theories lies in $U\oplus V$. These roots
span that subspace over the reals. An identification even after overall
reversal would therefore take its energy-orthogonal complement to itself
and reverse the spin there, which is impossible. This is why the example
includes $C$. Without it, simply exchanging left and right would identify
the two rank-16 examples.

## Controls from critical chains

These tests lie outside the torus reconstruction theorem. They check
which parts of the general proposal in
[Chatterjee, Ji and Wen, §IV](https://arxiv.org/pdf/2212.14432#page=14)
can be compared at the level of character formulas.

* **Critical Ising.** In (32) the electric and magnetic series are
  both $|\chi_{1/16}|^2$. The four components have rank three as
  character combinations, although they transform by the four-sector
  matrices in (33)–(34). Cycle exchange of this vector alone cannot
  label the two sectors separately.
* **Three-state Potts and tetracritical Ising.** In (73)–(76) two
  boundary pairings of the same doubled minimal-model data produce
  different torus functions. The diagonal one contains
  $|\chi_{1/8}|^2$ and the Potts one does not. The identification of
  symmetric subspaces after (69) is a different comparison from
  equality of every local field.
* **Doubled Fibonacci.** In (94), (96) and (98) the same four-sector
  modular action occurs on different gapless boundaries. The smallest
  positive primary dimension in the trivial component is respectively
  $7/8$, $4/3$ and $1/4$. The last value comes from the
  $(1/8,1/8)$ term displayed in (98). Pairing with the gapped boundary
  selects the first and fourth components, giving tricritical Ising,
  critical Potts and tetracritical Ising. This check concerns conformal
  weights and makes no inference about translation quantum numbers
  or stability.

The [exact checks](check-finite-shift-spectra.py) use the minimal-model
sine matrices in cyclotomic arithmetic. They verify the sector ranks,
$S,T$ covariance and the stated gapped-boundary pairings for these
four vectors.

There is a second obstruction even when no two series coincide.
Mignard and Schauenburg [Corollary 4.2](https://arxiv.org/pdf/1708.02796#page=6)
give braided-inequivalent centres with identical modular data, already
for twisted doubles of a nonabelian group of order $55$. This is a
categorical obstruction. It does not assert a pair of lattice CFTs
with identical defect partition functions. The pointedness step above
is essential to the argument from modular data.
