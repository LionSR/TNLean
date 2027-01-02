# Why a pure periodic state has a local absorption algebra

Here *periodic* means invariant under a fixed positive power of lattice
translation on the infinite line. It does not refer to a choice of
boundary condition on a ring.

**Claim.** For a pure periodic state of the fusion spin chain $B$,
the internal end $A_\pi$ in [the cut calculation](cut.md) is braided
commutative. The argument requires neither a gap nor a half-line duality
assumption. It works more generally on a translation-covariant line net
with the localized DHR braiding of
[Jones, Lemma 3.7 and Theorem 3.13](https://arxiv.org/abs/2304.00068),
when the DHR category is unitary fusion.

The point is that moving a field far away makes it indistinguishable
from a scalar in each fixed matrix element. That observation alone
cannot compare two **products** of fields moving together. Keep one
field fixed and contract the other order with its adjoint. The remaining
single field can be tested at infinity. A norm equality then rules out
all extra intermediate channels.

## Single fields can be tested far away

Write $(\pi,H,\Omega)$ for the pure-state representation, and for a
simple charge correspondence $X$ put
$\mathcal F_X=\mathrm{Hom}_B(X\otimes_B H,H)$.
For $f\in\mathcal F_X$ write $f(x)\xi=f(x\otimes\xi)$.
The space $\mathcal F_X$ is finite dimensional by rigidity. Moreover
$f g^*$ is scalar by irreducibility, giving its Hilbert space norm.

Take a power $\alpha$ of translation preserving the state and fixing
all simple isomorphism classes. Such a power exists since translation
permutes finitely many classes. It is implemented by a unitary $U$
fixing $\Omega$. For each $X$ choose a lift $s$ of $\alpha$ on $X$.
In the interval model this just translates the interval and its
morphism. In general use a unitary identification of the transported
correspondence with $X$. Thus $s$ translates both module actions and
the right inner product by $\alpha$. In particular
$x\otimes\xi\mapsto s x\otimes U\xi$ is unitary. Choose the sign of
translation to place $s^n x$ on the first side of the braiding.

A local vector of $X$ here may be taken to be an element of a
localizing frame times a local coefficient, or a finite sum of these.
They are dense. Such a vector commutes with all observables on
intervals disjoint from a sufficiently large enclosing interval.
For any fixed local $x$ and field $f$, set
$a_n=f(s^n x)$ and $\lambda_n=\langle\Omega,a_n\Omega\rangle$. Then

$$
                 a_n-\lambda_n 1\longrightarrow0
                     \quad\text{weakly as operators}.           \tag{1}
$$

Indeed the bounded operators $a_n$ eventually commute with each fixed
local observable, so every weak operator cluster point is scalar.
Subtracting the vacuum expectation leaves only zero as a cluster point.

Conversely, if $\langle\Omega,f(s^n x)\Omega\rangle\to0$ for all
local $x$, then $f=0$. The functionals
$f\mapsto\langle\Omega,f(x)\Omega\rangle$ separate the fields. In fact
one can replace $x$ by $b^*xc$ with local $b,c$ and use cyclicity of
$\Omega$ on both sides. Finitely many of these functionals still
separate since $\mathcal F_X$ is finite dimensional. Apply them to

$$
       f_n(x)=U^{-n}f(s^n x)U^n .
$$

These are fields of constant norm. All their indicated coordinates
converge to zero, forcing that norm to be zero. This is the only use
of invariance of the state. Mere covariance of a representation would
not give the fixed vector in this step.

## The two orders have the same norm

Take $f\in\mathcal F_X$ and a nonzero $g\in\mathcal F_Y$, scaled so
$gg^*=1$. In the absorption space of $X\otimes_B Y$ compare

$$
 A=f(1_X\otimes g),\qquad
 T=g(1_Y\otimes f)(c_{X,Y}\otimes1_H).
$$

Here $c$ exchanges separated localizing frames in the chosen order.
For fixed local $x$ and a localizing frame $y_j$ of $Y$, at all
sufficiently large $n$,

$$
 T(s^n x\otimes y_j)=g(y_j)f(s^n x).
$$

For frame vectors this is the separated flip. A local right
coefficient of $s^n x$ moves through $y_j$ by disjointness and the
balancing relation, so the identity holds for the stated dense set.

Contract the second input with $g^*$. Since the frame resolves the
identity, $g^*\xi=\sum_j y_j\otimes g(y_j)^*\xi$ and
$\sum_j g(y_j)g(y_j)^*=1$. Hence for the single field
$S=T(1_X\otimes g^*)$ we obtain

$$
            S(s^n x)=\sum_j g(y_j)\,a_n\,g(y_j)^* .
$$

Equation (1) gives $S(s^n x)-a_n\to0$ weakly. Testing the field $S-f$
far away proves $S=f$. Finally $TT^*=ff^*=AA^*$ by the unitary
braiding and irreducibility, while $TA^*=Sf^*=ff^*$. Thus

$$
                     (T-A)(T-A)^*=0 .
$$

This proves equality of the two products, including components through
representations different from $\pi$. By linearity and decomposition
into simples this is braided commutativity of the internal end. Reversing
the convention for the braiding gives the equivalent condition.

## A consequence for dualities

Let a bounded-spread automorphism of $B$ preserve the equivalence
class of $\pi$. Transport of the internal end preserves its algebra
isomorphism class, as in
[Evans–Jones, Theorem 5.21](https://arxiv.org/abs/2507.05185).
If its braided action fixes no Lagrangian **algebra up to isomorphism**,
the claim above forces $d(A_\pi)<D$ for any such pure periodic state.
Accordingly [the spectral conclusion](spectrum.md) holds whenever the
low-energy limit has these properties. No exact symmetry of the
finite-volume Hamiltonians is required by that implication.

For example on the qubit parity net the Kramers–Wannier automorphism
exchanges the two Lagrangian algebras $\mathbf1+e$ and $\mathbf1+m$.
The only other connected commutative possibility is the unit.
A pure state invariant under this automorphism is periodic since its
square translates the chain. Thus the fermionic possibility
$\mathbf1+\epsilon$ is excluded for **state invariance**. In
[Evans–Jones, Example 5.28](https://arxiv.org/abs/2507.05185)
the starting point can instead be covariance of a representation.
That weaker hypothesis alone does not give the invariant vector used
above. [Evans, Theorems 1.1 and 1.2](https://arxiv.org/abs/2611.27892)
already computes the unit algebra for specific critical states, with
additional duality results for the Ising states.
