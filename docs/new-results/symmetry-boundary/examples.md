# What the hypotheses distinguish

## Count the cost of one flip

Here is a sharp test for [the transfer of a gap](infinite.md).
Take a site with basis $|0\rangle,\ldots,|n-1\rangle$, $n\ge2$.
Give level $a$ energy $a$. Keep as symmetric observables exactly
the matrices preserving total grade modulo $n$. This is
$\mathcal C=\mathrm{Vec}_{\mathbb Z_n}$ with one copy of each
grade on a site. The physical extension is the ordinary spin chain.
Use the product state of zeros.

In its physical representation the basis consists of configurations
with finitely many nonzero entries. The symmetric representation
contains precisely the configurations of total grade zero. The reason
is elementary. To produce one of them from the all-zero state, use
the matrix unit on an interval covering all its nonzero entries.
It is symmetric exactly when the total is zero modulo $n$.

The physical gap is one. The symmetric gap is **$n$** since the
smallest nonzero multiple of $n$ costs $n$ units of energy. Two
sites of grades $1,n-1$ suffice. A charge-one excitation returns
to zero grade for the first time after $n$ copies, attaining
$g/n=1$.

To check the charge labels, the full spin algebra splits over $B$
by the grade change $c$. The summand for $c$ is generated on the
right by a single site shift by $c$, hence its correspondence has
rank one and the fusion order of $c$. Applied to the symmetric
representation it gives the Hilbert space of total grade $c$.
These $n$ spaces are inequivalent irreducible representations.
Indeed the projections onto words in expanding intervals converge
strongly to the projections onto individual configurations. Within a
grade the allowed matrix units then connect any pair. Between grades
a growing product of clock operators has different scalar limits.
Thus the free modules appearing in (2) of [the gap proof](infinite.md)
are $n$ distinct simples with the group fusion rule. In particular
$n_*=n$. There is no universal improvement of the divisor, even
within ordinary cyclic symmetries.

For $n=2$ the same model illustrates [the exterior formula](exterior.md).
In the even representation cut between two sites. A basis configuration
has even parity on both sides or odd parity on both. At the empty cut
the exterior commutant has dimension two. Its independent operators
are identity and right-half parity. At one missing qubit the two
outside parities can be chosen independently and determine the missing
bit. The commutant is now four-dimensional. Changing the total sector
is also possible with a missing site. The four maps to the odd
representation change that bit, with an independent weight for each
pair of outside parities. The same matrix-unit argument on the two
halves proves these counts.

To see how a *broken* phase changes the vacuum count, keep
the same qubits and parity symmetry but replace the Hamiltonian by
$\sum_j(1-X_jX_{j+1})/2$. The $X=+1$ product vector is cyclic
already for the even observables since the allowed $Z_j$ flip the
individual $X$ eigenvalues. To see that the restriction is pure, resolve
finite deviations with the bond measurements. The set of broken bonds
determines a finite deviation uniquely and the $Z_j$ connect them
all. In the
resulting representation the cheapest deviation has two domain
walls and energy two. Extension by the canonical parity average
gives the equal mixture of the two ordered states. They are disjoint
since averages of $X_j$ have opposite scalar limits. There are
exactly **two** physical vacua with a gap of two above them.
The twofold count is compatible with a gapped bulk.

## A line that disappears

Take the qubit parity net with one-site basis $0,1$, the two objects of
$\mathcal C=\mathrm{Vec}_{\mathbb Z_2}$. Use the one-vertex module and
$X=0\oplus1$. The two open lines $I$ and $Z$ generate
$\mathrm{span}\{I,Z^{\otimes n}\}$ on every interval. Their commutant is
the even algebra.

Keep the identity line. Give the $Z$ line the additional bond matrix
$J=E_{12}+E_{23}$. Its readings become
$(\alpha^*J^n\beta)Z^{\otimes n}$. Taking $\alpha=e_1$ and $\beta=e_2,e_3$
detects the line at lengths one and two respectively. At length three every
reading vanishes. All positive periodic traces of the extra line vanish
already at length one. This is why the [test](intervals.md) includes the
final generation check.

Conversely, if one keeps the two original lines and adds a line with
site $I\otimes(I+E_{12})$, the local observable algebra is unchanged.
Unrestricted open stacks see every polynomial $n^k$ by taking the
upper-right entry on $k$ lines. Their simultaneous coefficient space is
infinite-dimensional. These are tests on specified tensors. The extra
lines are not claimed to be simple unitary categorical defects.

## Same intervals, different ring

Keep the parity net and take two central caps with underlying object
$0$, the tensor unit. They have identical open readouts. Moving one
cap past input label $a$ has coefficient $+1$. For the other it has
coefficient $(-1)^a$. Thus moving the cut past a single qubit in the
second case conjugates by $Z$, reversing the sign of $X$ there.
For $-\sum_i X_iX_{i+1}$ the last bond therefore has opposite signs
in the two closures.

On a ring of $L\ge3$ qubits the product of all $X_iX_{i+1}$ is the
identity. The untwisted minimum is $-L$ and the other is $-L+2$.
Both are attained in the even $Z$-parity sector by adding the two
opposite $X$ configurations. Thus an all-interval identification
still needs a seam rule to predict the finite spectrum.

## A charge fixed to one site

Consider a different tempting shortcut. Could the invariance of a pure
state in [the locality proof](locality.md) be weakened to translation
covariance of its representation? The following cut answers no.

Take $X$ to contain all simples once. Fix one site at a simple charge
$b$ and all others at the unit, using the corresponding commuting site
pins and total charge $b$. This gives a unique ground vector and a gap
of at least one in that sector. In the two-sided limit its
representation is the increasing union, completed in norm, of
$\mathrm{Hom}(b,X^{\otimes I})$ with vacuum sites added on the outside.
It is irreducible. The compression of an operator in the commutant
to each stage commutes with a full matrix algebra and hence is scalar.
The stages are nested and dense. The same argument gives inequivalent
half representations for different total labels, since their common
finite stages are distinct blocks. Translations map the stages to
translated stages, but shift the location of the chosen charge.

At the cut the pair multiplicities are $P_{ij}=[b:i j]$ and the left
action is regular, so $R_{ij}=d_i d_j$. Rigidity gives
$\sum_i d_iP_{ij}=d_b d_j$. The count is $d_b^2D$.
In Ising order the labels as $\mathbf1,\psi,\sigma$ and take $b=\sigma$.
Then

$$
 P=\begin{pmatrix}0&0&1\\0&0&1\\1&1&0\end{pmatrix},
 \qquad d=(1,1,\sqrt2)^{\mathsf T},\qquad
 \|P^{\mathsf T} d\|^2=8>4=D .
$$

This pure state has a noncommutative internal end, since a connected
commutative one has dimension at most $D$. Its representation is
translation covariant. A localized charge is precisely what the
invariant-vector hypothesis prevents in this example.

## A parity diagnostic without a Hamiltonian

Let $B$ be the spin algebra invariant under simultaneously conjugating
all sites by $Z$. There are four elementary bulk sectors. Use the identity,
a local flip $\beta=\mathrm{Ad}(X_0)|_B$, right-half parity $\alpha$, and
$\alpha\beta$. Here $\alpha$ conjugates by $Z$ on sites $j\ge1$. On $B$ a
finite shift of the cut changes $\alpha$ by an inner automorphism.
Likewise $X_iX_j$ is even and moves the flip. Each automorphism is
localized in the sense of a DHR correspondence. For instance the
half-line parity acts trivially on each interval to the left or right of
its cut, and a string of $Z$'s transports the cut to any prescribed
interval. The associated rank-one right module therefore has a localized
basis in every sufficiently long interval. Products and inverses give the
same four sectors.

One can check distinctness directly in the algebra. Consider
$\prod_{j=-m}^m Z_j$ and $X_{-m}X_{m+1}$. Each eventually commutes with
every fixed local even observable. The first changes sign under $\beta$,
the second under $\alpha$. An inner automorphism cannot change the sign
of such a sequence of unitaries in norm. These exhaust the sectors by
the center theorem for the parity net, since the center of
$\mathrm{Vec}_{\mathbb Z_2}$ has four simples.

**A hand check of the degeneracy caveat.** Pair sites $-j,j+1$ for
$j\ge0$, putting each pair in
$(|00\rangle+|11\rangle)/\sqrt{2}$. This is a pure invariant state on the
two-sided chain, so its restriction to $B$ is pure. The products of $Z$'s
on $[-m,m+1]$ and the remote $X_{-m}X_{m+1}$ fix the state vector. They
converge strongly to the identity in its $B$ representation by eventual
commutation on the dense local vectors. Their signs distinguish all four
twists. Thus $A_\pi=\mathbf1$. On finite intervals of complete pairs the
local Hamiltonian $-X_0X_1-Z_0Z_1$ has these vectors as ground states.
There is a gap of two above an exponentially large ground space. This
is consistent with every fixed level collapsing to the ground energy.

## A critical example with all bonds active

Use the even CAR algebra, identified with $B$ by the interval
Jordan–Wigner transformation. Strings to the left cancel in even
monomials, so the identifications agree under interval enlargement.
The pure, number-conserving quasi-free state with covariance projection
$P$ onto the filled momenta $[-\pi/2,\pi/2]$ has

$$
   P_{jk}=\frac{\sin(\pi(j-k)/2)}{\pi(j-k)}\quad(j\ne k),\qquad P_{jj}=1/2 .
$$

This is the bulk half-filled XX ground state on even observables.
The use of parity
sectors and the half-chain covariance test is closely related to
[Evans, Proposition 4.1 and Theorem 4.3](https://arxiv.org/abs/2611.27892),
which treats the critical Ising states via the Araki–Evans criterion.
For these XX correlations one can see the obstruction directly from a
finite observable with a diverging signal-to-noise ratio.

* In the particle-hole Fock space of the projection, the CAR
  representation is irreducible. Indeed the particle and hole
  annihilators are obtained from the generators by projecting their
  test functions onto the empty and occupied subspaces. Their common
  kernel is the vacuum line. An operator in the commutant therefore
  acts by the same scalar on the dense finite excitations.
  Global parity acts by the excitation parity. Averaging weakly dense
  CAR operators with this grading shows that the even algebra generates
  both full diagonal blocks. Its even and odd representations are
  irreducible and inequivalent. A single Majorana interchanges them.
  Under Jordan–Wigner, conjugation by this Majorana on $B$ is the product
  of a flip and a half-chain parity, up to an inner automorphism.
* Let $C$ be the finite Hermitian matrix retaining just the entries of
  $P$ from a far left interval to a far right interval and back.
  Set $S=\mathrm{tr}(C^2)$. For the observable
  $O=\sum C_{ij}c_i^\dagger c_j$, the two- and four-point functions give
  $\omega(O)=S$ and
  $\mathrm{Var}(O)=\mathrm{tr}(P C(1-P)C)\le S$. Choose both intervals
  outside $[-m,m]$, extending to distance $m^2$. Then $S\to\infty$.
  For odd separations $4m<d<m^2$ there are at least $d/2$ contributing
  pairs and the squared entry is $1/(\pi d)^2$.
* Half-chain parity reverses the sign of $O$. The projection
  $1_{(0,\infty)}(O)$ converges strongly to one in the initial
  representation and to zero after the half twist, by the variance
  bound and eventual commutation with local even CAR operators.
  A fixed local Majorana also commutes with these remote even tests.
  This excludes both twists containing half-chain parity in CAR
  coordinates.

Consequently $d(A_\pi)=1<2$. The [spectral theorem](spectrum.md) applies
to any family in its scope with those limiting even correlations,
including interacting Hamiltonians. It uses no finite-size convergence
rate.

## A finite-size rate from a stronger trial state

The next estimate has a different hypothesis. It gives a useful
independent check on how many low levels are forced in a finite chain.

Take a Slater determinant $\Omega$ on $L$ sites with a filled interval of
equally spaced plane-wave momenta (a common boundary phase is allowed).
Let $H=\sum_X O_X$ be self-adjoint with even CAR terms on arcs of at most
$R$ sites, $\sum_X\|O_X\|\le JL$. Let
$\varepsilon=\langle\Omega,H\Omega\rangle-E_1$.
If at one Fermi edge there are $r$ consecutive occupied modes and $r$
consecutive empty modes, then

$$
  E_{r+1}-E_1 \ \le\ 2\varepsilon+
                   16(\pi+1)\,J R^2\,r/L.
$$

All trial vectors have the same number of particles. One can use the
full Hamiltonian or its compression to that sector, taking $E_1$
consistently. The bound requires no translation invariance or quadratic
form of $H$. For spin terms on an interval in the linear ordering,
parity averaging leaves their trial matrix elements unchanged and gives
even CAR terms by Jordan–Wigner. On a ring, a term crossing the chosen
cut can also be used within a fixed parity sector. Place the
Jordan–Wigner origin just before that arc. Changing the origin back
multiplies crossing strings by total parity, a fixed sign in this
sector. A proper arc has a spectator site, so the representation of
its even algebra in either total parity sector is faithful and retains
the norm.

**Proof.** Pair disjoint holes $h_q$ and particles $p_q$ across this edge.
The occupied and empty wave functions in a pair differ in momentum
by at most $4\pi r/L$. Let $a_q=c(p_q)$, $b_q=c^\dagger(h_q)$.
They all annihilate $\Omega$ and satisfy the canonical anticommutation
relations. The vectors $|q\rangle=a_q^\dagger b_q^\dagger\Omega$ are
orthonormal and perpendicular to $\Omega$.

For a homogeneous operator on $X$ and a creation or annihilation
operator of wave function $f$, the graded commutator has norm at most
$2\|f|_X\|\,\|O_X\|$. Only the part of $f$ on $X$ contributes.
Write $s=|X|$ and $O=O_X$. For $q\ne q'$ commute both annihilators on
the left to the right, then both creators on the right to the left.
All crossed contractions vanish by disjointness. Four graded commutators
bound $|\langle q|O|q'\rangle|$ by $16(s/L)^2\|O\|$.

For the diagonal put $D_a O=\{a,[O,a^\dagger]\}$. Suppressing the
index $q$, the CAR give

$$
 \langle q|O|q\rangle-\omega(O)
   =\omega(D_a O+D_b O+D_b D_a O).
$$

Indeed $a$ annihilates $b^\dagger\Omega$, so taking the expectation
of $a O a^\dagger$ there replaces $O$ by $O+D_aO$. Repeat for $b$.
The last term has the same four-commutator bound. Since
$D_{c^\dagger(h)}=-D_{c(h)}$, the first two terms subtract the same
sesquilinear form at $p$ and $h$. Align their phases at the center
of $X$. Then
$\|(p-h)|_X\|\le 2\pi r s\sqrt{s/L}/L$. The two applications of the
commutator bound give a difference at most
$16\pi r(s/L)^2\|O\|$.

The maximum absolute row sum of the trial compression after subtracting
the vacuum expectation is at most $16(\pi+1)JR^2r/L$. For the positive
operator $H-E_1$, adding the perpendicular vacuum line increases the
norm of this compression by at most $\varepsilon$. This follows by
applying Cauchy–Schwarz to its positive square root on the two
orthogonal summands. Min–max proves the estimate. ∎

This rate uses a specified finite Slater vector of controlled excess
energy. Local convergence to the infinite Fermi sea alone gives no such
control in this proof.
