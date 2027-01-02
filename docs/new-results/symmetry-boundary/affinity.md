# How to measure correlations without paying for a mixed buffer

This is the finite-dimensional step in the [residual charge theorem](residual.md).
It upgrades the [literal swap](swap.md). The exterior has access to
the purifying vectors of the local density matrices, so it can choose
a better contraction than a swap. This choice removes the dependence
on the entropy density. No limit of infinite-dimensional entropies
occurs.

## The measurement

Use the spaces and fields of [the swap calculation](swap.md). Abbreviate
$(a,d)$ to $A$, $(b,e)$ to $B$, and write $V_A=V_a$, $W_A=W_{ad}$.
The $(a,d)$ component of the vacuum gives a positive matrix $R_A$ on
$V_A\otimes W_A$ after tracing out $H_d$. Do **not** normalize each
block. Put $\tau_A=\operatorname{Tr}_{V_A}R_A$. For the channel
$F=F_u:W_A\to W_B$ let $X$ be the contraction
$$
    (V_A\otimes W_A)\otimes(V_B\otimes W_B)
       \longrightarrow (V_B\otimes W_B)\otimes(V_A\otimes W_A)
$$
which exchanges the $V$ indices and applies $F,F^*$ respectively
to the two $W$ indices.

In [the exterior map](swap.md) keep the two coordinate functionals
and replace the exchange of $H_d,H_e$ by **any contraction**
$H_d\otimes H_e\to H_e\otimes H_d$. It still intertwines both whole
interval algebras. The supremum of the absolute signal is
$$
     q_F=\left\|(\sqrt{R_B}\otimes\sqrt{R_A}) X
                       (\sqrt{R_A}\otimes\sqrt{R_B})\right\|_1 . \tag{1}
$$
Indeed write the two vector coefficients as matrices $C_A,C_B$ with
the exterior indices as columns, so $C_A C_A^*=R_A$. Maximizing
the pairing with a contraction gives the trace norm of
$(C_B^*\otimes C_A^*)X(C_A\otimes C_B)$. Polar decomposition gives
(1), including singular densities and infinite exterior spaces.
Only a finite-dimensional part of each exterior is needed.
This optimization uses no projection of an exterior map onto
an interior index.

## An estimate at one scale

For each $A$ choose a basis $v$ of $V_A$ and weights $p_v\ge0$ with
$\sum_{v\in V_A}p_v\le1$ (the sum is over basis indices).
Write $R_A=\sum_i\lambda_i|\psi_i\rangle\langle\psi_i|$ and set
$\psi_{vi}=(\langle v|\otimes1)\psi_i$. For $L>0$ form
$$
     G_A(L)=\sum_{\lambda_i\le L p_v}
                      \lambda_i|\psi_{vi}\rangle\langle\psi_{vi}|
                         \ \le\ \tau_A .
$$
Then
$$
          \boxed{\quad
      \operatorname{Tr}(G_B F G_A F^*)\ \le\ L\sqrt{q_F}.
                \quad}                                         \tag{2}
$$
There is no factor depending on the number of interior basis states.

To verify (2), pair the matrix in (1) with $X^*$. In blocks
$M_{ik}=(\sqrt{R_A})_{ik}$ and $N_{jl}=(\sqrt{R_B})_{jl}$ indexed by
the two interior bases, the resulting trace is
$$
 \sum_{i,k,j,l}\left|\operatorname{Tr}(N_{lj} F M_{ik} F^*)\right|^2.
$$
Indeed one copy gives the indicated trace and the other its complex
conjugate, since $M_{ki}=M_{ik}^*$ and $N_{jl}=N_{lj}^*$.
Keep the diagonal terms $i=k,j=l$ and take the inner product of
the unsquared entries with $\sqrt{p_i p_j}$. Cauchy–Schwarz gives
$$
   \sqrt{q_F}\ge \operatorname{Tr}(D_B F D_A F^*),\qquad
   D_A=\sum_v\sqrt{p_v}M_{vv}
      =\sum_{v,i}\sqrt{p_v\lambda_i}|\psi_{vi}\rangle\langle\psi_{vi}|.
$$
Now $D_A\ge G_A/\sqrt L$ and likewise for $B$. Positivity of
the trace of a product of two positive matrices proves (2).
No simultaneous diagonalization of $D_A,G_A,\tau_A$ is needed.

## How much did we discard?

Take the joint state $R=\bigoplus_A R_A$ on $V\otimes W$, where
$V=\bigoplus_a V_a$ and $W=\bigoplus_{a,d} W_{ad}$, extending by
zero on unused combinations. Its $W$ marginal is
$\tau=\bigoplus_A\tau_A$. Use an eigenbasis of its $V$ marginal with
eigenvalues $p_v$, common to all $d$ for a given $a$. Write
$I(V:W)=S(R_V)+S(\tau)-S(R)$, with natural logs. For $L>h>0$,
$$
 \sum_A\operatorname{Tr}(\tau_A-G_A(L))
 \le \operatorname{Tr}(\tau\,1_{\tau>h})+
                    \frac{I(V:W)+1/e}{\log(L/h)}.                \tag{3}
$$

Indeed let $m$ run over the eigenvectors of $\tau$ with eigenvalues
$t_m$. Complete the eigenvectors of $R$ through its kernel. Compare
the two ordinary probability measures with weights
$$
  \lambda_i|\langle v,m|\psi_i\rangle|^2,\qquad
    p_v t_m|\langle v,m|\psi_i\rangle|^2 .
$$
The expectation of the log likelihood ratio under the first law is
$I(V:W)$, by summing out the other indices. Its negative part has
mean at most $1/e$ by $-x\log x\le1/e$ applied under the second law.
Whenever $\lambda_i>L p_v$ and $t_m\le h$ the log ratio exceeds
$\log(L/h)$. This proves (3). All events involving zero probabilities
are interpreted on the support of the first law.

## The cost of suppressing the experiment

Here is the implication used in the proof. Let the buffer width
$r$ increase. Suppose the number of labels and channels is bounded
and $\dim W\le C e^{c r}$. For each $A$ choose channels $F:A\to B$
on the buffer spaces with
$$
 \sum_{F:A\to B} F^*F=1_{W_A},\qquad
 \big\|\sqrt{\tau_B}F-w_F^{-1/2} F\sqrt{\tau_A}\big\|_2=o(1).    \tag{4}
$$
The sum includes every target $B$, the weights stay between fixed
positive constants, and $\|\cdot\|_2$ is the Hilbert–Schmidt norm.
If $I(V:W)=o(r)$ then it is impossible to have
$q_F\le C e^{-\kappa r}$ for all channels with fixed $\kappa>0$.

Choose $0<\epsilon<\kappa/4$. Start at $h=1$ and put
$t=h e^{-\epsilon r}$, $L=h e^{\epsilon r}$. Write
$M(h)=\operatorname{Tr}(\tau 1_{\tau>h})$. We prove one implication
$$
                        M(h)=o(1)\ \Longrightarrow\ M(t)=o(1).  \tag{5}
$$
By (3), $\sum\operatorname{Tr}(\tau_A-G_A)=o(1)$, so
$\|\sqrt{\tau_A}-\sqrt{G_A}\|_2=o(1)$. Indeed the square is at
most $\operatorname{Tr}(\tau_A-G_A)$ by monotonicity of the square
root and positivity of trace products. For $P_A=1_{\tau_A>t}$,
$\operatorname{rank}P_A\le1/t$. Thus
$$
 \begin{aligned}
 w_F^{-1/2}\operatorname{Tr}(P_A F^*F\tau_A)
   &=\operatorname{Tr}(P_A F^*\sqrt{G_B} F\sqrt{G_A})+o(1)\\
   &\le \sqrt{L/t}\ q_F^{1/4}+o(1)=o(1).
 \end{aligned}                                                  \tag{6}
$$
In the second line take absolute values. The first line uses (4)
and Hilbert–Schmidt Cauchy–Schwarz, with all square roots bounded in
that norm by one. The second uses $\|F P_A\|_2\le1/\sqrt t$ and
$\|\sqrt{G_B}F\sqrt{G_A}\|_2^2\le L\sqrt{q_F}$ from (2).
Summing proves (5). After a **fixed** number $j>c/\epsilon$ of
steps, $h=e^{-j\epsilon r}$. Eigenvalues at most $h$ have total mass
at most $C e^{(c-j\epsilon)r}$, while (5) says the rest also have
vanishing mass. This contradicts trace one.

Only the correlations of the buffers with the interior were charged
in (3). The entropy of a buffer by itself can grow linearly in $r$
throughout this proof.
