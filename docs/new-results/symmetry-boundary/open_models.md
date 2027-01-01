# Open samples and exact zero modes

The constructed state is selected by local end terms on open samples.
The bulk interaction alone on another geometry can have extra ground
states. We spell out the distinction since a growing exact degeneracy
could otherwise simulate a closing gap.

## Selecting the ends

In [the gas](particles.md) add the projection onto an occupied first
site. Zero energy implies that amplitudes for moving a particle into
a neighboring blank agree up to a unit phase. The leftmost particle
can be moved to the first site, where its amplitude must vanish.
The ground subobject is exactly one blank word in the unit block.

In [the nested-pair chain](arches.md) forbid a minus sign at the
first site and a plus at the last. If a word is unbalanced, erase
all matched pairs, moving blanks as needed. The remaining nonzero
signs are a row of minuses followed by a row of pluses. Move a
surviving minus to the first site, or a surviving plus to the last.
Its amplitude vanishes, hence so does the original one by the
local isometric relations. All balanced words have their amplitudes
fixed by the all-blank component. Thus the common kernel is a single
copy of the unit, with precisely the vector $\Omega_N$ used there.

The product therefore has one copy of the unit as its ground
subobject on $P^N$. The free tensor functor of
[the diagonal extension](gluing.md) takes the ground projection
to the ground projection of the same Hamiltonian on the free
site. This follows by finite spectral calculus, or by applying the
functor to the finite spectral decomposition with its orthogonal
isometries. The free unit is simple. Thus there is one ground vector
in the direct sum of the simple blocks of the extended interval.

## What the open limit selects

On the product chain the translated bulk average of these states has
the limit in [the tag proof](tags.md). More explicitly the gas is
blank and any subsequential average for the other factor satisfies
the projection constraints with independent uniform signs. The
exterior-offset and balanced-cylinder calculation used only these two
facts for equality of local expectations. Hence all such averages
agree. Padding by blanks or ignoring the vanishing fraction of sites
within fixed distance of an endpoint gives the same answer.

The product limit has a unique state extension to $B'$. To see this,
the restriction of the cyclic representation of any extension to
the cyclic subspace for $B_0$ is the pure product representation.
The map from $J_{\mathbf1}$ sending $b\otimes\xi$ to $b\xi$ is
bounded by a finite right frame. Indeed expand in that frame and
use the row of represented frame operators on its coefficient
vectors. It intertwines $B'$ and is isometric on the initial
$1\otimes H_0$. Irreducibility of $J_{\mathbf1}$ makes its norm
square operator the identity. It takes the canonical vector to the
given one, proving uniqueness. Thus the extended open samples have
the required averaged limit as well.

When unused levels are added, impose their penalties also at the
ends. No illegal vector has zero energy. In the alternating
[change of sites](sites.md), the image of an $N$-cell Hamiltonian
on $V'$ is the same Hamiltonian surrounded by $m,\bar m$ on $N+1$
cells of $V$. Its ground subobject is $m\bar m$ and hence has
bounded multiplicities independent of $N$. This convention changes
terms within a fixed distance of the ends. Interior measurements
are read by the reverse padding map. They act identically on every
exterior ground multiplicity, since the middle ground subobject
is one copy of the unit. A final enlargement to blocks of the
original lattice preserves these assertions. If a physical path
module is used, with endpoint labels summed, the multiplicity of
each simple block is bounded by a constant from that finite module.

The limit state is pure. Therefore typical bulk positions also
select it in the following sense. For any finite set of local
observables and any tolerance the fraction of sites whose
expectations violate the tolerance tends to zero. Otherwise take a
weak subsequential limit of empirical measures on the compact
metrizable state space, extending finite states arbitrarily off the
sample. Its barycenter is the pure limit, so the measure is a
point mass. This contradicts positive mass on the closed violation
set. In particular one can select a sequence of positions in the
middle third with local convergence. This argument does not promise
convergence at every prescribed offset.

## Genuine positive energies

The extra neutral particle in the gas makes this check immediate
on all the constructed open chains. On one such particle the
phase can be gauged away. The finite energy form is
$$
            |f_1|^2+\sum_{j=1}^{N-1}|f_{j+1}-f_j|^2 .
$$
It has no kernel. The first $k$ sine modes with both ends set
to zero at the fictitious sites $0,N+1$ give a $k$-dimensional
trial space of energy at most $\pi^2 k^2/(N+1)^2$. The form with
the added right penalty $|f_N|^2$ is diagonal in those modes.
Tensor with the selected nested-pair vacuum and transport through
the free functor, legal summands and the two exterior legs. The
positive eigenvalues of the invariant one-particle subspace
survive all these operations. This produces arbitrarily many
low **positive** levels with bounded exact ground degeneracy.
On the infinite line [the residual theorem](residual.md) forces
the nontrivial residual sectors themselves to be soft, independently
of this neutral particle.

These are selected open boundaries. In particular the argument
does not remove the additional zero modes of an unselected
periodic bracket chain, or assert stability against perturbations.
