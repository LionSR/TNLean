# Closing a charge with just the twists it needs

The [untwisted bound](minimum.md) tests the vacuum weight. There
is an unconditional version if we can also vary the twist. The
microscopic calculation has a simple rule. To close a charge $z$,
use each simple boundary line it can become, **once**. A multiplicity
is an index to trace out, not a reason to count a second copy of the
same Hamiltonian.

## The spectral statement

Use the [path presentation](intervals.md) and a common bounded-range,
bounded-strength interaction of symmetric interval morphisms. Use
its transparent translates through each marked seam by the specified
transport. There are no extra pinning terms depending on the twist.
For a nonempty set $S$ of simple twists take the direct sum

$$
      H_S(L)=\bigoplus_{D\in S} H_D(L).
$$

Write $E_j(S,L)$ for the ordered eigenvalues with multiplicity.
For a simple bulk charge $z\in Z(\mathcal C)$ write $H_z(L)$ for
the Hamiltonian on the central cap
$\mathrm{Hom}(F_{\mathcal C}z,X^L)$, and $e_z(L)$ for its minimum.
The symbols $D$ and $z$ refer to different categories.
Let $T_z$ be the action on the module with its specified constraints,
as in the [seam formula](intervals.md). Define

$$
 m_{Dz}=\dim\mathrm{Hom}_{\mathcal E}(D,T_z),\qquad
 S_z=\{D:m_{Dz}>0\}.
$$

For any fixed $S$ containing $S_z$, and
$p=p(\mathcal E)$ the least rank of a nonzero indecomposable unitary
module for the symmetry, we have

$$
 \boxed{\quad e_z(L)-E_1(S,L)\to0
       \quad\Longrightarrow\quad E_p(S,L)-E_1(S,L)\to0 .\quad} \tag{1}
$$

For the unit charge this gives the [vacuum theorem](minimum.md).
For $S$ consisting of all simple twists, the conclusion holds **without
a condition on the bottom charge**. Indeed every bottom energy comes
from a simple central cap by (6) of [the interval proof](intervals.md).
Pass to a constant choice of $z$ on a subsequence where a proposed
positive separation persists and apply (1). This argument bounds the
spectrum of the indicated direct sum. No conclusion about a particular
summand follows unless its hypothesis is checked separately.

## Exact state transport before taking limits

Write $Y=X^L$, $W=\sum_m d_m^2$ and use the categorical
Hilbert–Schmidt normalization
$\mathrm{tr}_{F_{\mathcal C}z}(g^*g)=1$ for a vector $g$ of the
central cap. First allow a nonsimple twist, namely $T_z$ itself.
Define

$$
      \Psi_z(g)_m=\frac{d_m}{\sqrt W}\,
              (1_m\triangleleft g):T_z m\longrightarrow mY .
$$

This is an isometry by the module trace identity and the twist inner
product. It selects the morphism corresponding to
$1_{T_z}/\sqrt W$ in (6), so it intertwines all the symmetric terms,
including those crossing the seam. Equivalently the test on a cup in
the proof of (6) is exactly the commuting diagram for moving the seam.
For any physical path operator $a$ on the chain cut open at that seam,

$$
 \begin{aligned}
 \langle\Psi_z(g),a\Psi_z(g)\rangle
 &= W^{-1}\sum_m d_m\,\mathrm{tr}_{mF_{\mathcal C}z}
       ((1_m\triangleleft g)^*a_m(1_m\triangleleft g))\\
 &=\tau_Y((1\triangleleft gg^*)a)
  =\tau_Y((1\triangleleft gg^*)E_Y(a)).
 \end{aligned}                                                 \tag{2}
$$

Here $a_m$ acts on $mY$ by the matrices of $a$ on its simple summands.
Cyclicity and the [finite trace expectation](minimum.md) give the last
line. This is the invariant extension identity, exactly at finite
length for all these observables. It includes every fixed physical
interval away from the seam.

Resolve $T_z$ as the sum of the $D$ with multiplicities $m_{Dz}$.
By the same isometry resolutions and naturality used for (1) in
[the path construction](intervals.md), its twisted space is

$$
    \bigoplus_{D\in S_z}\mathcal H_D(Y)\otimes(\mathbb C^{m_{Dz}})^* .
$$

The Hamiltonian acts on this sum by $H_D$ times identity. Indeed each
module intertwiner commutes with the functor constraints in the prefix
rotation. All physical operators away from the seam also act on the
first factors only, by postcomposition. Discard cross blocks in the
density matrix and take the ordinary partial trace on each multiplicity
factor. The resulting density matrix on the sum with one copy per
simple twist has trace one and preserves **both** the energy and (2).
Extend it by zero to the remaining twists of $S$.

Use a lowest vector of $H_z(L)$ in this construction. Under the
hypothesis of (1) the resulting states have vanishing excess energy
on $H_S(L)$. Along any convergent bulk subsequence their limits are
invariant extensions by (2) and consistency of the conditional
expectations. The proof of the [minimum theorem](minimum.md) applies
word for word. In detail a finite sum of central caps is still a fixed
cap for [the fold](disk.md). Physical algebras on fixed intervals
away from the seam act blockwise and satisfy the same local commutator
rule. A gap above $k$ levels would force a split irreducible in the
restriction to $B$ and at most $k$ physical types, hence $k\ge p$
by the [endpoint argument](corners.md). This proves (1).

## Reading the result in central sectors

Take a subsequence on which the excitation energies of the separate
central caps above the overall minimum have limits, and suppose only
finitely many levels in the sum of all simple twists tend to zero,
with a gap above them. Let $n_w$ count such levels in a single copy
of the central cap $w$. For each $z$ with $n_z>0$ there is a constraint

$$
                 \sum_w n_w\sum_{D\in S_z}m_{Dw}\ \ge\ p .
$$

Indeed choose $S=S_z$ in (1) and use the central decomposition. This
test can be repeated for different module presentations with the
same interval category and transparent Hamiltonian. It is a necessary
condition. It does not assert that every nonnegative integral solution
can be realized.

For example the pinned $\psi$ in the [regular Ising
example](minimum.md) has one zero state on the untwisted ring.
The other simple twists $\psi$ and $\sigma$ have respectively three
and zero. For twist $D$ count
$\sum_m\dim\mathrm{Hom}(D m,m\psi)$. In central coordinates for a
modular Ising category, $w=(a,b)$ has underlying object $a b$.
There is one zero state in each of $(\psi,1),(1,\psi),(\sigma,\sigma)$.
The last charge needs the constituents of $1+\psi$, so the single
untwisted level alone cannot be used in (1). Each of the first two
charges already gives a bound on the $\psi$ twist alone.
