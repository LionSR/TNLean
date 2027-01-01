# A six-bit overgroup test

Use the [action on twelve points](twelve.md). Let $P$ contain
$H=S_4$ in that action. Suppose every element of $P$ has a cycle
type in the table there, allowing also the identity. We prove $P=H$.

**Partition into pairs.** Let $E$ stabilize the base point in
$P$. Only involutions can fix points, so $E$ is elementary abelian.
It contains $d=(12)(34)$ in $H$. The centralizer of $d$ in $H$
moves the base point through all four fixed points of $d$ since
$|C_H(d)|/2=4$. In $P$ the centralizer still has that orbit and
contains $E$, so has order $4|E|$. As $|P|=12|E|$, the conjugacy
class of $d$ has size three. Thus the Klein four subgroup $V$ of
$H$ consisting of the three double transpositions and the identity
is normal in $P$.

Each point is fixed by exactly one nonidentity element of $V$.
This gives three sets of four points each, and within each set
there are two $V$-orbits of size two. Call these six orbits pairs.
The action of $H/V$ is regular on the pairs and is the full $S_3$
on the three sets.

**The kernel on pairs is exactly $V$.** It is a group of six
independent possible bit flips. Every nonidentity word must flip
at least four bits since there are at most four fixed points. If
there are $m$ words, their total weight is at least $4(m-1)$
and at most $6m/2$ since a coordinate flips half the time or
never. Thus $m\le4$ and $V$ already gives four.

**There is no extra permutation of the pairs.** Otherwise,
after multiplying by an element of $H$, we have a nontrivial mask
$w$ exchanging the two pairs inside some of the three sets while
keeping the sets in place. Multiply by a three-cycle from $H$.
The product must have order three by the table. Cubing it
switches the two pairs in each set once per bit of the mask,
so the weight is even. Hence $w$ switches two sets, say 1 and 2.

Take a transposition $t$ of $H$ exchanging sets 2 and 3. It
switches the two pairs in set 1 by regularity. Thus $tw$ fixes both
pairs there and cycles the other four pairs in a single four-cycle.
A lift of this permutation to $P$ must have order four, so can fix
no point. It must flip both fixed pairs internally. Multiplying by
an element of $V$ that flips both makes four fixed points without
changing the four-cycle on pairs. This is impossible.

The [finite check](path_checks.py) also rules out all extra
stabilizer candidates directly, without using the mask argument.
