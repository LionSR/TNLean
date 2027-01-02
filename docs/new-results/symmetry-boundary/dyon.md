# A four-state input where the massive lines do not split off

For the [threshold theorem](classification.md) take
$\mathcal C=\mathrm{Vec}_{\mathbb Z_4}$ and the site with one copy
of each grade. As usual the construction allows a fixed blocking.
The center has sixteen labels $(a,b)$ modulo four. Fusion adds the
labels, twist is $i^{ab}$ and double braiding with $(u,v)$ is
$i^{av+bu}$.

Absorb the dyon $d=(2,2)$. Its twist and self-braiding are both
one and $d+d=0$, so $A=0\oplus d$ is a condensable algebra
with the ordinary subgroup multiplication. Here $0$ denotes the
vacuum label. Right modules have the eight labels
$$
               [a,b]=\{(a,b),(a+2,b+2)\}.
$$
Indeed a module action of $d$ identifies the two grades of each
orbit with inverse maps, so there is a single simple per orbit.
Tensoring over $A$ gives addition of orbits. This description of
the **fusion rule** does not set the associator to one.

Double braiding with $d$ is $(-1)^{a+b}$. The four local labels
are the first row of this table.

| labels | their squares | allowed thresholds |
| --- | --- | --- |
| $[0,0],[0,2],[1,1],[1,3]$ | $[0,0]$ | $0,0,0,0$ |
| $[0,1],[0,3],[1,0],[1,2]$ | $[0,2]$ | $m,m,m,m$ |

The twists on the first row are $1,1,i,-i$, the double semion
order. The residual theorem forces those four thresholds to vanish.
Adding the first row permutes the second transitively, forcing
its four thresholds to agree. Every $m\ge0$ satisfies the remaining
inequalities. The [realization](gluing.md) produces these tables
with **the same state and absorption algebra**. The nontrivial
residual order itself forces bulk gaplessness. One may omit the
extra neutral particle of [the gas](particles.md) here. The vacuum
of the nested-pair chain already has spectrum $[0,\infty)$, so
(4) of the gluing proof still gives every ray $[e_a,\infty)$.

**A hand test for independence.** If the second row came from
stacking a separate two-label sector with the first, some label
outside the first row would square to the vacuum. Every label
there instead squares to the nontrivial boson. The group of
right-module labels is a nonsplit extension of $\mathbb Z_2$
by the first row. This rules out a decomposition preserving those
sectors and their fusion. Arbitrary unitary factorizations after forgetting the symmetry
are outside this test.

This is why the [independent register](control.md) and this example
answer different questions. The register can be removed without
changing any residual channel. Here two lines from the tunable
part can fuse to a nontrivial line in the compulsory gapless part.
