# A fixed interaction with an exceptional short-volume ground line

This is the construction behind `TNLean/MPS/Examples/Weyl/`. It concerns SPWC10
(arXiv:0909.5347), Theorem 5, source lines 850--880, and settled
[#10386](https://github.com/LionSR/TNLean/issues/10386). Its place among the readings of that
theorem is recorded in `docs/paper-gaps/spwc10_ground_state_dichotomy_quantifiers.tex`.

## Statement

There is one positive interaction on seven sites of physical dimension five such that, for every
volume \(M\ge7\), the periodic Hamiltonian formed from its translates has a one-dimensional
kernel, spanned by a vector that every translated term annihilates. For \(M\ge8\) the kernel is
spanned by the periodic trace vector of one site-independent tensor of bond dimension five. For
\(M=7\) no nonzero kernel vector is fixed by the cyclic translation, so at any bond dimension an
ordinary periodic trace vector in the kernel is zero. The theorem is
`MPSTensor.ShortMomentum.exists_seven_site_interaction_without_short_fixed_ground` in
`SectorModel.lean`.

## The Weyl letters

Fix a primitive fifth root of unity \(q\). For \(u,v,i,j\in\mathbb Z/5\mathbb Z\), set
\[
 W(u,v)_{ij}=\begin{cases}q^{ui}&j=i-v,\\0&\text{otherwise},\end{cases}
 \qquad
 W(a,b)W(c,d)=q^{-cb}W(a+c,b+d).
\]
The three letters of the main sector are
\[
 X=W(1,0),\qquad Y=W(0,1),\qquad Z=q^{-1}W(-1,-1),
\]
so that \(XY=qYX\), \(YZ=qZY\), \(ZX=qXZ\) and \(XYZ=1\).

A word with letter counts \((a,b,c)\) has virtual charge \((a-c,b-c)\pmod5\). At fixed length the
charge determines the three counts modulo five, because three is invertible modulo five. At length
seven every charge except zero occurs; at length eight every charge occurs. Hence the tensor is
injective at every length at least eight and not at length seven, where every word is traceless.
Every length at least eight is a nonnegative combination of three and five and has a word of
nonzero trace.

The matrices \(D_{u,v}=q^{-uv}W(-u,-v)/5\) satisfy
\(\operatorname{tr}(W(p)D_r)=\mathbf1_{p=r}\). The boundary vectors of a given length are therefore
the vectors whose coefficient at a word is the phase of the word times a function of its charge.

## The kernels of the main sector

At seven sites, two explicit words detect unequal cyclic phases at each of the 24 nonzero charges.
Two boundary vectors that agree across the cyclic cut therefore vanish, and the periodic kernel of
the main sector at seven sites is zero. The same detection holds at every length at least seven,
after appending one copy of each letter, and closes the ring onto the periodic trace line. The
one-step intersection property holds for every shared middle of at least eight sites by the full
word span, and for the two shorter overlaps by finite charge bridges. So at every length at least
eight the periodic kernel is the line of the trace vector.

## The interaction

Two further physical letters carry the particle sector, whose local vector is the one-particle
vector with a primitive seventh root of unity as weight. The interaction is the orthogonal
projection onto the complement of the sum of the seven-site boundary space of the main sector and
the line of the particle vector. Mixed words are excluded, so the kernel is the sum of the two
sector kernels. The particle sector contributes its line at seven sites, on which translation acts
by a nontrivial seventh root of unity, and nothing at larger volumes.

## What it shows

The source fixes the ordinary site-independent periodic trace expression (lines 790--793), states
uniqueness "for every \(N\)" (lines 851--857), and derives the same matrices only for larger
lengths \(N'>N\) (lines 877--879). The model satisfies that eventual conclusion. It refutes only the
strengthening to every permitted volume: there the zero-momentum condition on the short chains is an
additional hypothesis. The model says nothing about volumes below seven, for which the source gives
no convention, nor about matrix product states with site-dependent matrices.
