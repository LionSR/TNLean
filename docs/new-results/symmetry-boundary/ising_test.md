# Reading the test on one Ising bond

Work on a qubit chain with parity generated locally by $Z$.
Keep the even observables $N$. Take
$$
       h_{j,j+1}=\frac{1-X_j X_{j+1}}2 .
$$
Each domain wall in the $X$ basis costs one. Use the restriction
of the all-$+$ product state to $N$. The all-$-$ state gives
the very same restriction. This symmetric state is pure.
Indeed an odd local operator becomes even on multiplying by
$X_j$ far away. In the all-$+$ representation $X_j$ tends
strongly to one on local preparations. Thus the even algebra
acts irreducibly there.

In the convention $\mathcal C=\mathrm{Vec}_{\mathbb Z_2}$, write
$m$ for the odd field with trivial half-braiding and $e$ for the
parity twist. The two possible nontrivial condensates are
$B_m=\mathbf1\oplus m$ and $B_e=\mathbf1\oplus e$. The extension
for $B_m$ is the ordinary spin algebra. The twist and the odd
field have double braiding $-1$.

**Test $B_m$.** Insert the twist along a half-chain, ending
between sites $j$ and $j+1$. Only that bond changes. Its $X_jX_{j+1}$
changes sign, so the inserted energy relative to the original
Hamiltonian is $X_jX_{j+1}$. The twist field is a unit vector
in the excluded component. Its [local test](local_certificate.md) is
$$
                D_\delta=X_j X_{j+1}-\delta 1 .
$$
This lies in $N$, so use $a=D_\delta$ in the certificate.
Its measured expectation is $1-\delta$. One bond rules out
every proposed threshold above one.

This bound is sharp. A local change leaves equal signs at
infinity in the ordinary sector and opposite signs in the
twisted sector. In the latter case the wall count is odd,
at least one. A single wall achieves one. These finite
modifications span the respective cyclic spaces, and the
Hamiltonian is diagonal. The excluded labels $e,em$ thus
have threshold one. The odd label $m$ is absorbed since acting
by $X_j$ fixes the product vacuum.

**Test $B_e$.** Now the odd field is excluded. Use $X_j$
itself. It commutes with every term, so $D_\delta=-\delta 1$
and even the smallest positive proposed threshold fails.

**Where did the two spin vacua go?** For $0<\delta\le1$ the
test states on the $B_m$ extension are the mixtures of the two
product states. Indeed the given nearest-neighbor marginal
already forces a density matrix on any interval to live on
the span of all-$+$ and all-$-$. Tracing out one additional
site kills their off-diagonal entry in the $X$ basis. The
choice of phase for the odd ending gives the two extremal
states, as in [the simplex rule](test_states.md). The symmetric
state alone is still pure. The physical spin representation
induced from it has two vacua.
