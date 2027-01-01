# Returning to the prescribed microscopic sites

The [diagonal construction](gluing.md) gives a positive,
frustration-free model on a chain for $\mathcal C'$ with site $Y'$.
Its center is identified with $\mathcal U=Z(\mathcal C)$. We give
the details needed to move it to the requested chain without
changing its absorption algebra, marked thresholds or kernel counts.
The local terms are positive and annihilate the chosen vacuum
throughout. The same is true on the finite samples with
[selected ends](open_models.md).

## Adding unused levels on a site

First stay within one unitary fusion category. Let $u:Y\to V$
be an isometry, where $Y$ contains every simple, and put $p=u u^*$.
Write $u_I=u^{\otimes |I|}$. For an observable $a$ of the larger
site chain and an interaction term $h$ of the smaller one use
$$
       E_I(a)=u_I^*a u_I,\qquad \Gamma_I(h)=u_I h u_I^* .
$$
The compressions are compatible under enlarging intervals. Lift
the state by $E$, each term on its own interval by $\Gamma$, and
add $\Delta(1-p)$ per site for $\Delta>\max_a e_a$.

Consider simultaneously all charged representations, including
the vacuum. On a charge $z$ the subspace with every site allowed
is the range of the decreasing limit of the finite products
of the $p_i$ in that representation. It identifies with the
original charged Hilbert space by
$$
    x:V^I\to V^I Fz
              \quad\longmapsto\quad
       (u_I^*\otimes1)x u_I:Y^I\to Y^I Fz                       \tag{1}
$$
on projected local preparations. Indeed in computing the norm,
the input is already in the allowed copy by the state. On the
output only the projections on $I$ are needed, since those outside
act on the original vacuum. The resulting inner product is exactly
the inner product of the compressed fields. Naturality of the
half-braiding gives consistency when a site is added. Lifting a
small field with $u_I,u_I^*$ proves density. The compression of
any local observable to the allowed subspace acts there by $E_I$.

This subspace is cyclic for the larger algebra in each representation.
For a local field on $I$ resolve $1_{V^I}=\sum_i t_i t_i^*$ with
$t_i:Y^I\to V^I$, possible since all simples occur in $Y^I$.
On the allowed input each contribution is obtained from the small
field $(t_i^*\otimes1)x u_I$ by acting on its lifted output with
$t_i u_I^*$. This proves cyclicity, using nonempty intervals.

Restriction to the allowed subspaces therefore identifies **all**
intertwiner spaces. For surjectivity extend a small intertwiner $S$
on sums of vectors $a_i\xi_i$ with allowed $\xi_i$ by
$\sum a_i\xi_i\mapsto\sum a_i S\xi_i$. The matrix of inner products
uses just the represented positive matrix $[E(a_i^*a_j)]$ on the
allowed subspaces. Intertwining this matrix bounds the extended
norm by $\|S\|$ and makes the formula well-defined. This construction
respects the action of another central line. Indeed on allowed
vectors use lifted fields as in (1). Applying two such fields on a
common interval inserts $u_I^*u_I=1$ between them, and multiplying
the charge legs commutes with compression. Thus the identification
preserves the internal-end multiplication and all projections onto
right-module labels, including their multiplicities. In particular
purity is preserved.

Each lifted term commutes with every $p_i$. On the allowed subspace
its action is the old one. On the orthogonal complement the
positive sum of penalties is at least $\Delta$, by
$\sum_{i\in I}(1-p_i)\ge1-\prod_{i\in I}p_i$. The positive form sum
is the sector generator by the same local-core argument as in
[the nested-pair model](arches.md). The projections splitting
free charges commute with these local observables. In each simple
sector the part below $\Delta$ is therefore unchanged. Since the
old spectra already contain the entire rays above their thresholds,
the **spectral sets** and kernels are unchanged even on the larger
sites. There may be new multiplicities.

## Moving the cuts of the chain

Use an invertible $\mathcal C$–$\mathcal C'$ bimodule implementing
the **specified** center equivalence (1) of [the gluing](gluing.md).
This uses [Etingof–Nikshych–Ostrik, Theorem 1.1](https://arxiv.org/abs/0909.3140).
For the unitary choice view a bimodule as a module for
$\mathcal C\boxtimes(\mathcal C')^{\rm op}$ and use
[Giorgetti–Yuan–Zhao, Corollary 4.14](https://arxiv.org/abs/2312.12019).
Here the opposite reverses the product. For equivalences of
unitary fusion categories and their centers see also
[Reutter, Theorems 1 and 5](https://arxiv.org/abs/1906.09710).

Use the associated linking multifusion category, with diagonal
corners $\mathcal C,\mathcal C'$ and the bimodule and its dual
off diagonal. Equivalently use module endofunctors of the sum of
the regular module and its Morita partner, with the product order
giving the stated corners. Take a finite object $m$ going from
the first to the second corner, large enough that
$$
               V=m\bar m,\qquad V'=\bar m m
$$
contain all simples in their respective categories and $V'$ contains
$Y'$. Indeed take all off-diagonal simples with sufficiently large
multiplicity. For a simple $b$ of the second corner and an
off-diagonal simple $u$, choose $v\subset u b$. By rigidity
$b\subset\bar u v$. The first corner is the reflected argument.

First add unused levels from $Y'$ to $V'$ as above. Then group the
same alternating sequence of $m,\bar m$ in the other order. On
intervals the map from the $V'$ chain to the $V$ chain is
$$
                  h\longmapsto 1_m\otimes h\otimes1_{\bar m}.
$$
It increases the length by one. Choose the opposite offset for the
reverse map, which pads by $\bar m,m$. The two composites are
ordinary interval enlargements, proving a unital isomorphism of the
infinite chains preserving translations. All interactions and
local expectations transport through it.

For clarity the marking of a charge is preserved as well. In the
center equivalence of a bimodule the two representatives $z,z'$
are identified through maps $z m\simeq m z'$ natural in every
off-diagonal object, compatible with both actions and tensor
products. Together with the dual maps these are the half-braidings
in the linking category. On a field pad as above and move its
trailing $z'$ through $\bar m$ by that map. Naturality preserves
inner products and products of fields. The two composites again give
ordinary enlargements by the half-braiding rule. This verifies the
charge identification in this specific interval isomorphism.
The common local commutator, hence every generator, is transported
unitarily on a dense local core.

## Blocking the original site

Some power of the prescribed $X$ contains $V$. Indeed let $X^k$
contain every simple. Its fusion matrix is strictly positive by
rigidity. Perron–Frobenius gives diverging multiplicities of every
simple in $X^{kn}$ because $d_X>1$. Apply the first operation again
to $V\subset X^{kn}$. The blocked chain has exactly the required
local algebras on intervals of blocks. They exhaust the original net
and the field modules by cofinality. The Hamiltonian now has finite
range and a fixed period in the original sites. Neither this choice
of period nor the selected state depends on the table of costs.
If $X$ is the unit of the trivial category, the sole threshold is
zero, but that chain has no positive spectrum. This explains the
dimension qualification in the [statement](classification.md).
