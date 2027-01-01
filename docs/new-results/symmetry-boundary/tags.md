# How the exterior reads a height

Here we prove the purity and charge tests for [the nested-pair
model](arches.md). All probabilities refer to the commuting local
projections reading signs, and optionally the tags $(a,t)$. Their
joint spectral measures allow ordinary measurable events, for example
reading all sites outside an interval. Finite cylinders suffice by
approximation.

## What a local field cannot change

Write $\mu$ for the independent uniform sign law on the infinite line.
Every vector in the vacuum Hilbert space, and in each local DHR
sector, has sign law absolutely continuous with respect to $\mu$.

Indeed a vector $T_x\Omega$ made on an interval $I$ has exterior
sign law bounded by $\|T_x\|^2\mu$ on the exterior. This follows
because it intertwines all exterior observables. For a full
$\mu$-null event, its projection onto exterior signs is still null,
as each of the finitely many interior words has strictly positive
probability independent of the exterior. The corresponding joint
projection therefore kills each local preparation, hence all
vectors by density. This includes the vacuum sector. In particular
every such sign record is recurrent almost surely. This uses the
usual recurrence of the symmetric random walk on $\mathbb Z$, with
independent holding steps.

Suppose now that a unit vector $\xi$ satisfies every local
projection constraint. Its sign law must be $\mu$ itself. By (1)
of [the construction](arches.md), two balanced sign patterns on the
same interval have the same probability even after conditioning on
any event in the exterior signs. This implies invariance under
every finite permutation of the signs. Indeed fix an interval
containing the permutation and fix its word and permuted word.
Their total displacement $h$ is the same. Take the height at the
left edge to be zero and fix a level below $-|I|-1$. Extend the
two words in the same exterior record to the last visit to this
level on the left and the first on the right, starting on the right
at height $h$. Both visits exist almost surely. This gives balanced
words. The choices partition the exterior by countably many
finite cylinders, each determined by the signs read up to the
visits. The equality on each cylinder therefore proves invariance.
The Radon–Nikodym derivative relative to $\mu$ is invariant under
the countable group of finite permutations. The Hewitt–Savage
zero-one law makes it constant.

## Reading an interior displacement from its exterior

Each up step is paired with its first return step. Almost surely
every bracket is paired and there are infinitely many pairs
surrounding a fixed interval. Given the signs, the tag on each
pair is an independent draw with probabilities $d_a^2/(mD)$, common to its two ends. To verify
this for any finite collection, enclose its endpoints in a balanced
interval using recurrence, and apply (1) there. In the range of
$v_w v_w^*$ the expectation of a tag projection is the scalar
given by closing the indicated cups. The tag weights multiply.
This computation still holds conditioned on exterior signs by
commutation. Taking all finite collections proves the assertion.
The same argument requires only absolute continuity and the local
projection conditions.

From the exterior record, list the successive unmatched left
brackets on the left, nearest first. On the right list the unmatched
right brackets, also nearest first. These lists are determined
without looking inside. On the left, scan backwards and cancel
pairs entirely in the left half. On the right scan forwards and
cancel pairs entirely in the right half. Recurrence makes both
remaining lists infinite.

Write $L_i,R_j$ for the two lists of tags, starting with index one.
If the inside has $p$ unmatched right and $q$ unmatched left brackets
after cancellation, the full pairing gives
$$
               L_{p+k}=R_{q+k}\quad(k\ge1),\qquad
               h=q-p .
$$
Thus the two infinite lists eventually agree at offset $h$.
The offset is unique almost surely. Two different offsets would
make an independent random tail eventually periodic. There are only countably
many eventually periodic tails. Each has probability zero since its
first $n$ entries have probability at most $p_{\max}^n$ for a fixed
$p_{\max}<1$. The two lists themselves are strongly correlated.
Only the law of one list needs to be atomless. In particular the total
displacement $h$ is a measurable function of **the exterior
record** for every ground vector considered here. For example,
if the interval swallows one up bracket and nothing else, then
$L_k=R_{k+1}$, while an empty interval would require $L_k=R_k$.
Both conditions together force a constant tail.

The exterior event for a given offset acts on the ground vector
as the interior displacement projection. For two ground vectors
on different sides of a local field, that field intertwines the
exterior projections. This first holds on cylinders and then on
measurable events by the spectral theorem. Orthogonality deletes
every term changing the interior displacement. It is crucial that
we can now sum out **all** tags before applying the weighted loop
test in (2) of [the construction](arches.md).

## Recovering every matrix element

For an ordinary local observable $O$ on $I$, split its two sign
indices. Different displacements contribute zero. For equal
displacements complete to a common balanced interval by the same
exterior partition used in the permutation proof. For its two
words $w,w'$ the contribution is
$$
       \langle\xi,P_{w'} O P_w\xi\rangle
         =(v_{w'}^* O v_w)\,\mu(0^{|J|}).
$$
In this formula $J$ is the completed interval and the parentheses
give a scalar since the tensor unit is simple. This follows by
applying (1) on both sides. Each summand is independent of $\xi$.
The sums converge by Cauchy–Schwarz on orthogonal cylinders.
Therefore every such vector state equals the original $\eta$.

Finally, for any projection $p$ in the commutant of the vacuum
representation, $p\Omega$ satisfies every local constraint. If
nonzero its normalized state equals $\eta$. Consequently
$\langle X\Omega,pY\Omega\rangle=\|p\Omega\|^2\eta(X^*Y)$ for
all local $X,Y$. Cyclicity makes $p$ scalar, also if $p\Omega=0$.
This proves irreducibility. Equality of vector states on an
irreducible representation forces proportional unit vectors by
weak density. Thus the GNS vacuum is simple.
