# How many energies verify a proposed torus theory?

The [inverse theorem](finite-shift-spectra.md) reconstructs an unknown
theory at a single fixed twist order. A different experiment starts
with a proposed theory and checks it against an unknown one. In that
case the order may depend on the proposal. We count the energies
needed **once the marked bulk is available**.

## The experiment

Take two theories with $d>0$ compact bosons. Label their shifts by
integral momentum and winding coordinates. Choose some orders $n$
and some fluxes at each order. A candidate passes if there are
additive matchings $\alpha_n$ of the marked shift data with

$$
 f'_n(\alpha_n a)\le f_n(a)
$$

at every chosen flux. Here $f_n(a)=\min_{x\bmod n=a}Q(x)$ is the
rescaled lowest energy. Thus the candidate need only exhibit **one
state below or at the quoted cost** in each matched sector.

A matching preserves the iterated twist phase. Equivalently it lifts
to an isometry of the bulk over the specified map of fluxes. For
the sharp rational result we keep one more piece of information.
Require $\det\alpha_n$ to equal $1$ or $-1$ modulo $n$, with one sign
for the entire modulus. The condition is independent of the integral
bases and necessary for a matching coming from an integral charge map.
It records a generator of the top exterior power up to sign. At
composite order an abstract bulk isometry can forget it.

**Sharp counts.** A test succeeds if the passing candidates are
precisely the theories isomorphic to the proposal, preserving
orientation and local products. The following are worst-case counts
for this one-sided test.

| Proposals | Number of flux energies | Construction |
| --- | ---: | --- |
| All tori | $d^2+1$ | Balance the left-right products |
| Rational tori, ordinary marked bulk | $2d$ | Measure a full chiral frame |
| Rational tori, consistent determinant sign | $2d-1$ | Measure all but one chiral direction |

The upper bounds use one sufficiently large finite order and work
against **all** candidate tori. Only the last row checks determinants.
The lower bounds allow arbitrary finite orders, even with a common
choice of matchings under reduction. The last two lower bounds already
hold with rational candidates. The cost of matching bulk data, the
precision of the measurements and the physical size of the order are
separate resources.

The [criterion for an individual proposal](finite-shift-criterion.md)
explains exactly when fewer energies suffice. It splits the problem
into a test of real linear inequalities and a test of lattice gluings.

## A single energy can identify a rational circle

At $R^2=2$ take $n=12$ and the flux $(2,1)$. Its lowest cost is $4$.
The spin is $2$ modulo $12$. Every candidate lift $y$ of cost at most
$4$ obeys $|2s'(y)|\le4$. Hence $s'(y)=2$ and the lift must be purely
left-moving. In momentum and winding coordinates its two integer
entries multiply to $2$. This forces the squared radius $2$ or $1/2$,
which are dual. One reading suffices even without the determinant
condition in this example.

## Why large order helps

Write $B$ for the spin pairing and $r=2d$. Take reference vectors
$x_i$ of cost at most $M$ and a level $n>2M$. Any passing candidate
has lifts $y_i$ of their matched labels with $Q'(y_i)\le Q(x_i)$.
Polarizing the matched twist phases gives the pairings modulo $n$.
The estimates

$$
 |B'(y_i,y_j)|\le\sqrt{Q'(y_i)Q'(y_j)}\le M,\qquad
 |B(x_i,x_j)|\le M
$$

force **exact** equality of all pairings. The candidate lifts need
not have been chosen coherently. This argument makes them coherent.

Suppose first that the $x_i$ span over the reals. Take $r$ independent
columns $X$ and the corresponding columns $Y$. Nondegeneracy gives an
isometry $E=YX^{-1}$ for $B,B'$ carrying every $x_i$ to $y_i$.
Let $J=|\det X|$ and take $n$ divisible by $J$. Lift the matching to
an integer matrix $F$. Since $Y-FX$ is divisible by $n$, the adjugate
formula makes $E$ integral. Its determinant has absolute value one by
unimodularity of both pairings.

One can require agreement with the proposed matching at any prescribed
smaller order $k$ by choosing $kJ\mid n$. The argument gives
$E\equiv F\bmod k$. It need not realize the particular matching at the
large order itself.

## Rational proposals

Use $d$ independent purely left-moving charges and $d-1$ independent
purely right-moving charges. They exist because the chiral subspaces
are rational. For these charges $Q(x)=|B(x,x)|$, so the exact pairings
and the cost bounds force the candidate lifts to have equal costs
and the same chiralities.

Complete the matrix $X$ of these $r-1$ columns by the normal $z$
defined by $B(z,v)=\det[X,v]$ for every $v$. It is integral by
unimodularity and purely right-moving. Its signed square length is
$\det(X^TBX)/\det B$ by the cofactor formula. It is nonzero. Choose
$n>2M$ divisible by $J=|\det[X,z]|$.

Form the candidate normal $z'$ from $Y$ in the same way. The candidate
left columns span its left space. Thus $z'$ is purely right-moving
and has the same signed length as $z$. For
$\det F\equiv\varepsilon\bmod n$, $\varepsilon\in\{1,-1\}$,

$$
 B'(z',Fv)=\det[Y,Fv]\equiv
 \varepsilon\det[X,v]\equiv\varepsilon B'(Fz,Fv)\pmod n.
$$

Therefore $\varepsilon z'\equiv Fz\bmod n$. Append $z$ and
$\varepsilon z'$ to the two lists. The integral argument applies.
The resulting isometry preserves both chiralities, hence the energy
as well. Measuring a full $2d$ chiral frame instead avoids the normal
and the determinant condition.

### Why the sign matters

Consider $R^2=15$ and $(R')^2=5/3$. They are unequal even after
duality. The pure charges $(15,1)$ and $(5,3)$ both cost $30$.
At every finite order the two charges can be matched preserving spin.
Use the following matrices at prime powers and combine by the
Chinese remainder theorem.

$$
 F_{\ell}=
 \begin{cases}
  \begin{pmatrix}0&5\\1/5&0\end{pmatrix} & \ell=3,\\[3pt]
  \begin{pmatrix}1/3&0\\0&3\end{pmatrix} & \ell\ne3.
 \end{cases}
$$

The denominators are invertible at the indicated prime. The determinant
is negative at three and positive elsewhere. The matchings defeat any
single left-moving minimum test on the first circle. Conjugating
by a sign change of winding gives the right-moving example.
If the test uses any other nonzero minimizing lift, a small change of
radius strictly decreases its cost, since $m^2/R^2+w^2R^2$ has nonzero
derivative there. A zero charge has zero cost everywhere. Thus without
the sign condition even one rational boson can require two tests.

## General proposals

Work in real chiral coordinates $u=(u_+,u_-)$ where the reference
energy matrix is the identity and $B=S=\operatorname{diag}(I_d,-I_d)$.
We need a spanning list of charges with positive weights satisfying

$$
 \sum_i w_i u_{i,+}u_{i,-}^T=0.
$$

Start with $d^2$ pairs $(e_j,e_k)$ of standard basis vectors and one
pair $(-\mathbf1,\mathbf1)$ of all-minus and all-plus entries. They
span the $2d$ coordinates. Their mixed matrices are the matrix units
and minus their sum. Thus all weights can start at one. Small
perturbations preserve spanning and admit positive weights. Fix the
last weight and solve for the others in the perturbed matrix basis.
Choose a perturbation with rational coefficients in the charge basis
by density. Clear denominators and adjust the weights.

Take $n$ as in the integral argument. Pull back the candidate energy
by $E$ and let $A$ be its matrix in these coordinates. It is positive
symmetric with $SAS=A^{-1}$. The positive definite matrix
$W=\sum_i w_i u_i u_i^T$ is block diagonal. Hence

$$
 0\ge\sum_i w_i\big(Q'(y_i)-Q(x_i)\big)
 =\operatorname{tr}((A-I)W)
 =\tfrac12\operatorname{tr}\big((A+A^{-1}-2I)W\big)\ge0 .
$$

The matrix $A+A^{-1}-2I$ has eigenvalues $(\lambda-1)^2/\lambda$,
so equality forces $A=I$. This proves the claim. In particular the
selected charges minimize in their reference sectors. Apply the proof
to the reference with the identity matching and minimizing lifts.

If the upper bounds are relaxed by $\epsilon_i\ge0$, use
$M=\max_i(Q(x_i)+\epsilon_i)$ in the choice of level. The same integral
argument works. Each eigenvalue of the relative energy matrix satisfies

$$
 \frac{(\lambda-1)^2}{\lambda}
 \le \frac{2\sum_i w_i\epsilon_i}{\lambda_{\min}(W)} .
$$

## Why fewer probes can fail

### A generic metric needs at least $d^2+1$

The cover of the torus moduli space parametrized by $(G,\Theta)$
is a connected open real analytic manifold of dimension $d^2$.
For any fixed list of at most $d^2$ integral vectors, the map to
their energies has locally constant rank on a dense open set. Indeed
a nonzero maximal minor can vanish on no open set. Intersect these
sets over the countably many lists.

At any point in this residual set, choose any proposed list of at most
$d^2$ measurements, possibly at different levels. Pick one minimizing
lift at each measured label. If the energy map of these lifts has rank
below $d^2$, the constant rank theorem gives a positive-dimensional
family on which all these costs are unchanged. If the rank is $d^2$,
the inverse function theorem allows all the costs to decrease at once.
Either way the identity matching passes, since each new minimum is
bounded above by the cost of the old lift. The integral isometry orbit
is countable, so there are inequivalent passing candidates.

### A missing direction

Choose one minimizing lift for each test. Write $W$ for their real
span and $T$ for its orthogonal complement under $B$. If $T$ contains
a mixed direction $(p,q)$ with both components nonzero, every chosen
lift $(u,v)$ satisfies $p^Tu=q^Tv$ in orthonormal chiral coordinates.
Consider

$$
 K=\begin{pmatrix}0&-pq^T\\-qp^T&0\end{pmatrix},
 \qquad E_t=(I+tK)(I-tK)^{-1}.
$$

The matrix $K$ is skew for $B$. Thus $E_t$ is a spin isometry. At
$t=0$ the derivative of $Q(E_t(u,v))$ is $-8(p^Tu)^2$.
If it vanishes, $K$ kills the lift, so its cost stays fixed.
Every other chosen cost decreases for small positive $t$.
The metric changes since $K$ is nonzero and symmetric. The integral
orbit of a positive form is locally finite since a bound on its Gram
matrix bounds the integer columns of a change of basis from a fixed
form. Hence the identity matching passes on inequivalent theories.

For a rational proposal one can choose $(p,q)$ rational in the charge
basis. The formula for $K$ uses the two chiral projections and the
energy inner products, which are rational in this basis, so rational
$t$ gives rational candidates.

It remains to consider $T$ contained in a single chiral space. Indeed,
a vector space covered by two subspaces is contained in one of them.
This already proves that **every** proposal needs at least $d$ tests.

### With the determinant sign, some rational proposals need $2d-1$

Take $d$ circles, all at squared radius $9$. In coordinates
$x=(u,v)=((m+9w)/18,(m-9w)/18)$ the energy and pairing are

$$
 Q=18(u^Tu+v^Tv),\qquad B=18\operatorname{diag}(I_d,-I_d).
$$

The lattice is $L_I$ in the following family of gluings,

$$
 L_\gamma=\{(a,b)/18:a,b\in\mathbb Z^d,\ b\equiv\gamma a\bmod18\}.
$$

With at most $2d-2$ costs, $\dim T\ge2$. By the missing-direction
argument we can assume $T$ is purely right-moving, exchanging left
and right if needed. Choose integer vectors $u,v$ in its right
coordinates independent modulo three. This is possible since the
integer points of a rational subspace form a primitive sublattice.
Put

$$
 A=uv^T-vu^T,\qquad \gamma=I+6A.
$$

Then $A$ kills the right component of every selected vector,
$A\ne0\bmod3$, and $\gamma^T\gamma\equiv I\bmod36$.
Consequently $L_\gamma$ is even and unimodular. Evenness follows
by comparing the squares of $a,b$ modulo $36$ and unimodularity
from the $18^d$ choices in the gluing subgroup. It contains all the
chosen lifts. Its two pure lattices are still $\mathbb Z^d$ with
Gram matrix $18I_d$. An oriented isometry from $L_I$ preserving the
energy must act by a signed permutation in each. Thus $\gamma$ would
be a signed permutation modulo $18$. But it is the identity modulo
three and nonidentity modulo nine. This is impossible.

The label matching must also take each chosen lift to itself at all
measured orders. Away from three use the identity. At three use the
identity on the left and the rational orthogonal matrix

$$
 R=(I+3A)(I-3A)^{-1}
$$

on the right. Its denominator is invertible at three, it fixes the
chosen right components, $\det R=1$ and $R\equiv\gamma\bmod9$.
This maps $L_I$ onto $L_\gamma$ over the integers localized at three.
Indeed the gluing condition there is equality modulo nine on the
source and multiplication by $\gamma$ modulo nine on the target.
At two the gluing conditions agree, and all other primes see no
gluing condition. Reduce in oriented integral bases at each prime
power and combine by the Chinese remainder theorem. Both lattices
have equal covolume, so the matchings have determinant one, preserve
spin and agree under reduction. Each candidate minimum can only fall.

### Without the determinant sign, some rational proposals need $2d$

Take $d$ circles at squared radius $15$, replacing $18$ by $30$
in the gluing for $L_I$ and both forms. With at most $2d-1$ lifts
we may assume $T$ contains a nonzero rational right-moving vector $v$.
Reflect the right component in $v^\perp$ **at three only**.

Concretely, let $r$ be the rational reflection
$z\mapsto z-2v(v^Tz)/(v^Tv)$. The candidate lattice $M$ consists
of rational vectors belonging to $(1\oplus r)L_{I,3}$ at three and
to $L_{I,p}$ at every other prime $p$, where a subscript denotes
extension to the $p$-adic integers. These are full local lattices
even if three divides the denominator of $r$. They determine a
global lattice by the Chinese remainder theorem, as explained in the
[gluing argument](finite-shift-criterion.md#the-arithmetic-test).
It is even unimodular, with the same positive real form on the
ambient space. The local maps preserve spin and fix every chosen lift.
Reduction gives passing matchings at all levels.

An oriented isometry of the theories would preserve the two chiral
spaces. Write it as $U\oplus V$ with rational orthogonal $U,V$.
At five it would preserve the original gluing. Thus it preserves the
pure local lattices and $U\equiv V\bmod 5$. At three compose with
$1\oplus r^{-1}$ to preserve the original gluing. Then
$U\equiv r^{-1}V\bmod 3$. Taking determinants gives

$$
 \det U=\det V,\qquad \det U=-\det V,
$$

since at each odd prime the signs are distinct. This is impossible.
The reflection need never be reduced as a standalone integral matrix.
Only the map between the two different local lattices is reduced.

These lower bounds concern one-sided tests on the given labels.
Equality tests that can reject a lower energy, and measurements
beyond the specified bulk and costs, are separate questions.

## Formal scope

The [integral extension](../../TNLean/Algebra/ChargeFrame.lean)
is proved for a more general spanning condition. It suffices that
the probe subgroup contain $J L$ and that $n=Jk$ with $k\ge2$.
One can always impose this last condition when choosing a large order.
The proof needs no finite-rank assumption.

The [balance lemma](../../TNLean/Algebra/ChargeBalance.lean)
uses an equivalent argument avoiding the matrix inverse. Pair each
probe $u$ with $v=Su$. The two weighted lists have the same second
moments. For a candidate form $R$ pulled back to the reference space,

$$
 R(u)+R(v)\ge 2B(v,u)=2Q(u).
$$

Sum with the weights. A passing list forces equality in every row.
Apply the same bound to $tv,tu+z$ for all real $t$. The quadratic
terms cancel. The remaining affine inequality forces its linear
coefficient to vanish. Thus the polar forms agree against each $u$,
which suffices by spanning.

The [combined theorem](../../TNLean/Algebra/ChargeProbes.lean)
takes a balanced spanning certificate, the order conditions, a
marked bulk isometry and one state under each threshold. It proves
existence of a charge identification preserving all vertex powers
and signs up to a quadratic rephasing. A full rational chiral frame
is balanced with partners $\pm u$. The omitted-normal construction,
the count $d^2+1$, the lower bounds and the error estimate are proved
in this note. They are outside the formal theorem.
