# An energy bound for one fixed charge experiment

The qualitative theorem needs only [a finite spectral cutoff](affinity.md).
Here we give an independent estimate with explicit dependence on the
entropy. It applies to the same [two-copy charged swap](swap.md).
Normalize its local field $x$ by a fixed constant so that $T_x$ is a
contraction. On success, measure the sum of the energies of the two
copies in the pair of sectors $(z,\bar z)$. Include the success
probability in the reported weight.

Let $S(r)$ and $s$ be as in [the entropy argument](entropic.md)
on the chain after adjoining the absorbed fields. There are constants
$C_0,C_1,c>0$ independent of both lengths such that with
$$
                   D_r=2(S(r)-rs)+C_0\ge1
$$
the following holds for every sufficiently large $r$. There are
arbitrarily long interiors and a choice among the fixed finite list
of swap types with
$$
 \boxed{\quad
 \left\|1_{[0,C_1D_r/r]}(K_z\otimes1+1\otimes K_{\bar z})\,
           T_x(\Omega\otimes\Omega)\right\|^2
                   \ge c\,e^{-4D_r} .\quad}                     \tag{1}
$$
Positivity gives the same lower bound when measuring only the
first copy. The experiment is specified by simple labels and
isometries, with no optimization over all local fields. The exterior
map is used only to **prove** its weight. No control of the interior
length in terms of $r$ is asserted.

For example $S(r)-rs=O(\log(2+r))$ gives polynomially large weight
through $O(\log(2+r)/r)$. This is a statement about a long-interval
swap. It gives no exponent for the spectral function of a fixed
single-site operator.

## Channels counted in both directions

Keep the notation of [the matrix estimate](affinity.md). Use a full
orthonormal basis of isometries $s:a\to b Z$ for all $a,b$ instead of
choosing one. Write $F:A\to B$ for each resulting buffer channel,
including its coordinate $u:d\to e Z$. Here $A=(a,d)$ and $B=(b,e)$.
Set
$$
       \alpha_F=\frac{d_b}{d_a d_Z},\qquad w_F=\frac{d_a d_d}{d_b d_e}.
$$
Then
$$
 \sum_{F\text{ out of }A}\alpha_F F^*F=1,\qquad
 \sum_{F\text{ into }B}\alpha_F w_F F F^*=1 .                   \tag{2}
$$
For the first identity, sum (2) of [the swap calculation](swap.md)
and use the dimension of $a\bar Z$. For the second, reverse the
lines. Since $\|s^\sharp\|^2=d_a/d_b$ and
$\|u^\sharp\|^2=d_d/d_e$ by closing the simple legs, the normalized
reverse channel is $\sqrt{d_b d_d/(d_a d_e)}\,F^*$. The reversed
bases after normalization are orthonormal by the same trace identity
applied to two basis vectors. Apply the first formula to $\bar z$.
The dimension of $Z$ on each unit component equals $d_z$. Indeed
the half-braiding with any connecting simple makes these dimensions
equal, and the common positive dimension function is multiplicative
and unital on the center.

## A comparison of two ensembles

The shorter route uses one finite fact. Prepare two lists of positive
matrices $X_i,Y_i$ with the **same scalar weights** $r_i\ge0$.
Let
$$
 X=\sum_i X_i,\quad Y=\sum_i Y_i,\quad
 \tau=\sum_i r_i X_i,\quad \tau'=\sum_i r_i Y_i .
$$
Assume $\tau,\tau'$ have trace one. Define
$C_X=\sum_i r_i\log r_i\,\operatorname{Tr}X_i$, with $0\log0=0$,
and likewise $C_Y$. Put $X_\delta=X+\delta 1$ and similarly for
$Y$, for $\delta>0$. Then
$$
 -\log\operatorname{Tr}(X_\delta Y_\delta)
 \le S(\tau)+C_X+C_Y+
                \operatorname{Tr}((\tau-\tau')\log X_\delta).     \tag{3}
$$

Here is the whole argument. For positive $P,Q$ of full rank and
any density matrix $\sigma$,
$$
 -\log\operatorname{Tr}(PQ)\le S(\sigma)+
               D(\sigma\Vert P)+D(\sigma\Vert Q).
$$
Use $\operatorname{Tr}(PQ)\ge\operatorname{Tr}
\exp(\log P+\log Q)$ by Golden–Thompson and the Gibbs
variational bound at $\sigma$. The relative entropy denotes
$\operatorname{Tr}(\sigma(\log\sigma-\log P))$, even if $P$
is unnormalized. Joint subadditivity gives
$$
 D(\tau\Vert X_\delta)\le\sum_i D(r_i X_i\Vert X_i)=C_X.
$$
Treat $\delta1$ as one more component with weight zero. We have the
same bound for $\tau',Y_\delta$. Apply the overlap inequality at
$\sigma=\tau'$. Replace
$S(\tau')+D(\tau'\Vert X_\delta)=-\operatorname{Tr}\tau'\log X_\delta$
by the corresponding expression at $\tau$ plus the displayed error.
This proves (3). If $\tau'=\tau$, taking $\delta\downarrow0$ gives
$\operatorname{Tr}(XY)\ge\exp(-S(\tau)-C_X-C_Y)$ even for singular
matrices. This comparison uses the existing QICLean inequalities
listed in [the checks](checks.md).

## Apply the comparison to a charged swap

Take $R,V,W,\tau,p_v,\psi_{vi},\lambda_i$ as in
[the matrix calculation](affinity.md). Use a single index $j=(A,v,i)$
for a component in the following ensembles on $W$. Set
$$
 X_j=\sqrt{p_v\lambda_i}\,|\psi_{vi}\rangle\langle\psi_{vi}|,
 \qquad r_j=\sqrt{\lambda_i/p_v},\qquad
 Y_j=\sum_F\alpha_F F X_j F^* .
$$
Extend the rectangular maps by zero outside their blocks.
If $p_v=0$ the component carries no weight and may be dropped.
The outgoing identity in (2) preserves each trace, so $C_Y=C_X$.
Summing over $j$ gives
$$
 \begin{aligned}
   \sum_j r_j X_j&=\tau,\qquad \sum_j r_j Y_j=\tau',\\
   2 C_X&= S(R_V)-S(R),\qquad S(\tau)+2C_X=I(V:W).
 \end{aligned}
$$
In the second line the two parts of $\log(\lambda_i/p_v)$
give the two entropies. This is the cancellation that matters.

On the other hand $X$ consists of exactly the blocks $D_A$ in the
proof of (2) of [the matrix calculation](affinity.md). Thus
$$
       \operatorname{Tr}(XY)=
         \sum_F \alpha_F\operatorname{Tr}(D_B F D_A F^*)
                 \le\sum_F\alpha_F\sqrt{q_F}.                    \tag{4}
$$
For a finite experiment we may write (3) as
$$
 \sum_F\alpha_F\sqrt{q_F}+2\delta\operatorname{Tr}X+\delta^2\dim W
 \ \ge\ \exp(-I(V:W))
            \left(\frac{\delta}{1+\delta}\right)^\epsilon,
 \qquad \epsilon=\tfrac12\|\tau'-\tau\|_1 .                       \tag{5}
$$
Indeed $\|X\|\le1$ since each $D_A$ is obtained by pairing
$\sqrt{R_A}$ with $\operatorname{diag}(\sqrt{p_v})\otimes
|h\rangle\langle h|$ on any unit vector $h$ of the buffer, and both
Hilbert–Schmidt norms are at most one. Subtract the midpoint of the
spectral interval of $\log X_\delta$ in the error term of (3).
The traces of $\tau,\tau'$ agree. This gives the exponent in (5).

Now fix $r$ and take interiors tending to infinity along
[the entropy subsequence](entropic.md) so that $I(V:W)\le D_r$.
In the limit $\epsilon$ vanishes. Indeed
$F\tau_A^\infty=w_F\tau_B^\infty F$ and the incoming identity in
(2) give $\sum_F\alpha_F F\tau^\infty F^*=\tau^\infty$.
The dimension of $W$ is fixed at this step, so we can then let
$\delta$ decrease to zero. The sum of the $\alpha_F$ is bounded
independently of $r$ and $n$. Therefore
$$
                \liminf_n\max_F q_F\ge c_0 e^{-2D_r}.             \tag{6}
$$

One can use (6) directly for the qualitative [residual theorem](residual.md).
Since $D_r=o(r)$, these overlaps cannot all be exponentially small
in $r$. The [spectral cutoff proof](affinity.md) is an alternative
that uses only the outgoing frame and scalar relative entropy.

## From overlap to measured weight

Use [the energy filter](buffer.md) with cutoff $g$ even when there
is no gap. The only change in that argument is that the low part of
the first measure, on $[0,g]$, contributes at most a constant times
$\|1_{[0,g]}(K_{\rm pair})T_x\Omega^{\otimes2}\|$ by Cauchy–Schwarz.
Indeed the error of the smoothed step on that interval is at most
one. Here $K_{\rm pair}=K_z\otimes1+1\otimes K_{\bar z}$.
All constants absorb the finite normalization of the field and
the two coordinate functionals. Therefore
$$
 q_F\le C\left(e^{-\mu r/2}+e^{-g r/(8u)}+
              \|1_{[0,g]}(K_{\rm pair}) T_x\Omega^{\otimes2}\|\right).
$$
By (6) some channel has $q_F\ge(c_0/2)e^{-2D_r}$ for all sufficiently
long interiors on the subsequence. Take $g=C_1D_r/r$. Since
$D_r=o(r)$ and $D_r\ge1$, first choosing $C_1$ large and then $r$
large makes the two exponential errors smaller in total than half
this lower bound after including $C$. Squaring gives (1).
