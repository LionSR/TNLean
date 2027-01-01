# One local limit at almost every translated field

Fix a quantum spin on the square lattice and a finite region $R$. Change the interaction by a Hermitian matrix on $R$, repeated at every translate. How often can the local ground state keep changing appreciably with the side of the torus?

**A full-measure result.** Fix the whole background interaction first. For Lebesgue almost every such field, one density matrix $\rho$ and one finite constant $C$ work on **every** sufficiently large square torus, for **every** normalized ground vector. Its spatially averaged $R$-marginal is within $C/\sqrt L$ of $\rho$ in full trace norm. If the ground line is unique, the estimate holds at each position. The proof needs no spectral gap.

**Consequence for Question 9.** At a field in this full-measure set, suppose in addition that the ground line is unique and the gap is uniformly positive on all large tori. Then one repeated tensor per accuracy suffices with bond polynomial in $1/\varepsilon$. Its normalized pure state uses the original physical alphabet. Its local error has a limit. The polynomial's prefactor can depend on the field through $C$. The result gives neither a bound uniform over the whole interaction class nor a statement that any prescribed field, in particular zero, belongs to the full-measure set.

[Cirac, Garre-Rubio and Pérez-García](https://arxiv.org/pdf/1903.09439#page=15) pose the local problem in §2.2. [Titov](https://github.com/DTitovAI/physics-commons-research/blob/9c4aac79e1a764ce83157de7b7930854a638a627/pc-12187-folded-grids/proof.md) gave an all-large-torus construction for individual accumulation points and a polynomial result for nearest neighbours under a power-rate hypothesis. Sections 1–3 below give a quantitative way to obtain a rate. Section 4 gives a variant of the tensor argument using a small ensemble of conditional states and exact cancellation between grids. The Lean proofs in this change cover Sections 1–3. Section 4 is a mathematical application, with its separate inputs identified below.

## 1. A surface estimate

Put all offsets of the background and $R$ in an $r\times r$ square, translating them if necessary. Let $h$ be an arbitrary Hermitian matrix on that square. Shorter terms can be extended by identities and added. For $L\ge r$ write

$$
 H_L(h)=\sum_{v\in(\mathbb Z/L)^2}\tau_v(h),
 \qquad e_L(h)=L^{-2}\lambda_{\min}(H_L(h)).
$$

The matrix norm without subscript is the operator norm. Rayleigh's inequality gives $|e_L(h)-e_L(k)|\le\|h-k\|$. Also, for $r\le n\le m$,

$$
 |e_n(h)-e_m(h)|\le 8r\|h\|/n. \tag{1}
$$

Cut the side-$nm$ torus into $m^2$ squares of side $n$, closing each on itself. Per block at most $2rn$ anchors change a term, and each difference has norm at most $2\|h\|$. The closed copies attain their minima simultaneously on disjoint sites. Divide the norm difference by $(nm)^2$ to get $4r\|h\|/n$. Repeat with $m,n$ exchanged and add. No intermediate Hamiltonian needs a gap.

## 2. One bound for all pairs of volumes

Let $O$ be Hermitian on $R$, understood inside the offset square. Put $f_n(t)=e_n(h+tO)$, $B=\|O\|$ and $A=8r(\|h\|+(T+1)B)+1$ for $T\ge0$. On $[-T-1,T+1]$ the right side of (1) is at most $A/n$. Every ground-state expectation $a$ of the translated field per site satisfies

$$
 |a|\le B,\qquad f_n(s)\le f_n(t)+(s-t)a \quad(s\in\mathbb R).
$$

Call any $a$ satisfying these two conditions a bounded supporting slope. Existence follows by testing $H_n(h+sO)$ on a normalized ground vector at $t$. For $K>0$ with $K\ge16AB$, the following maximal estimate holds, where $|\cdot|$ denotes Lebesgue measure.

$$
 \left|\left\{t\in[-T,T]\ \middle|\
 \begin{array}{l}
 \text{some }r\le n\le m\text{ and supporting slopes }a,b\\
 \text{at }t\text{ for }f_n,f_m\text{ satisfy }n|a-b|^2\ge K
 \end{array}\right\}\right|
 \le \frac{256AB}{K}. \tag{2}
$$

For each witness set $d=|a-b|$ and $u=8A/(nd)$. Then $0<u\le1$ since $d\le2B$ and $nd^2\ge K$. For any $N\ge m$, choose slopes $p(s)$ of $f_N$ with $|p|\le B$. They are decreasing in the weak sense by the two supporting inequalities at any two points. At the left endpoint,

$$
 f_N(t)-u p(t-u)\le f_N(t-u)
 \le f_n(t-u)+A/n\le f_N(t)-ua+2A/n.
$$

The other endpoint and the slope $b$ obey the corresponding inequalities. Hence

$$
 p(t-u)-p(t+u)\ge d-4A/(nu)=d/2,
 \qquad u\le (16A/K)(p(t-u)-p(t+u)).
$$

Select disjoint open intervals whose fourfold enlargements cover all centers, using the Vitali covering lemma. Any finite subfamily admits a **single** $N$ large enough for every witness. Its slope drops sum to at most $2B$. Thus the enlarged lengths sum to at most $8(16A/K)2B$. The disjoint family is countable, so this proves (2). Allowing $n=m$ also bounds the spread inside a degenerate ground space.

The tail order in (2) cannot be improved from the scalar hypotheses alone. Take the concave functions $f_n(t)=-|t-1/n|$. For $0<t\le1/4$ take $n=\lfloor1/(2t)\rfloor$ and $m>1/t$. The slopes are $+1$ and $-1$, giving $n|a-b|^2\ge1/t$. This example concerns the estimate on functions. It makes no claim about a gapped spin system.

## 3. From a line of fields to a matrix

Send the threshold in (2) to infinity and exhaust the real line by bounded intervals. Almost every point on **each** field line admits one bound on $n|a-b|^2$ for every pair. To change lines without choosing measurable eigenvectors, use the bad set of supporting slopes. For fixed volumes and threshold the defining inequalities are closed in the field and the two slopes, by continuity of the energies. Projecting away the compact slope intervals preserves closedness. The union over volumes is Borel.

Parameterize the field as $z+z^\dagger$ with $z$ an unrestricted complex matrix on $R$. This surjective real-linear map has the same null sets by pullback as Lebesgue measure on Hermitian matrices, by splitting off its kernel and applying Fubini. Apply Fubini to the lines $z+tM$, and translate back by a fixed $tM$. The bound holds at almost every $z$ in direction $M$. Intersect the finitely many full-measure sets for $M=E_{ji}$ and $M=iE_{ji}$, where the $i$ in the prefactor denotes the imaginary unit.

Pairing with $M+M^\dagger$ gives twice the real part or minus twice the imaginary part of an entry of the averaged matrix. Therefore all entries of the difference between any two averaged marginals at $n\le m$ are bounded by constants times $1/\sqrt n$. The trace norm is bounded by the sum of the entry moduli. A subsequential limit exists by compactness of density matrices. Comparing any finite-volume choice to this one subsequence proves the rate for all choices with the same limiting matrix. Translations preserve a unique ground line, so the pure density is translation invariant and its average is its actual regional state.

### A two-spin check of the field calculation

Use $Z$ with eigenvalues $\pm1$, horizontal term $Z_x Z_{x+1}$ and field $-tZ_x$. Rows are independent. In a periodic row let $a,b$ count the $++$ and $--$ bonds. Oppositely oriented unequal bonds occur equally often. The magnetization is $a-b$, the number $a+b$ has the parity of $L$, and the row energy is

$$
 -L+(2-t)a+(2+t)b.
$$

For $0<t<2$ it is minimized at $(0,0)$ for even $L$ and $(1,0)$ for odd $L$. The per-site slopes are $0$ and $-1/L$. At $t=2$ both a fully polarized row and a maximally alternating row minimize, so an order-one discrepancy is possible. This illustrates precisely why the supporting-slope bound allows exceptional parameters. The example uses the averaged statement and has degeneracies.

## 4. From a finite rate to one repeated pure tensor

Here is a construction for general finite interaction range. Assume the local limit and bound in Section 3 at the chosen interaction and assume uniqueness and gap $\Delta>0$ uniformly at that one interaction. Use $q\ge2$ physical letters. Write $d=q^{|R|}$, $J=2d^2+1$, and choose an integer $m\ge\max(r,2,\lceil\log_q J\rceil)$ with the side-$2m$ hypotheses valid. Define $b=m+3$.

**Fold and keep an ensemble.** Map each coordinate $i$ of the $2m$ torus to $\min(i,2m-1-i)$. Each resulting open-square site owns four spins. A nearest-neighbour pair folds to neighbours or a single site, so a term of bounded diameter retains bounded diameter. The strength per site is bounded independently of $m$ since its four preimages each meet a bounded number of original terms. Regrouping is unitary, so the ground line and gap are unchanged.

Use the [finite-range polynomial open-square theorem](../../TNLean/PEPS/Approximation/RangePolynomialPEPSClosedConstant.lean) with site dimension $q^4$. This is TNLean's range extension of the [open-square polynomial PEPS result](https://github.com/openai/math/tree/main/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026). A normalized open PEPS of bond $D_0\le C_0 m^c$ is within $1/m$ of the folded vector up to phase. Project the three other spins at each site in a product basis, retaining the lower-coordinate sheet. Each positive-probability outcome gives a normalized $q$-letter open PEPS of bond at most $D_0$ by contracting physical indices locally.

For each outcome average its $R$-marginal over the $(m-r+1)^2$ anchors whose offset square fits in that sheet. The outcome-weighted mean is within $2/m$ of the exact side-$2m$ marginal, by tracing out the projected spins, translation invariance and trace-norm contraction. Carathéodory's theorem for the real vector space of complex $d\times d$ matrices represents this very same mean with at most $J$ outcomes. Write the selected vectors and weights as $u_j,p_j$.

**Make one pure tile.** Use coordinates $0,\ldots,b-1$ on a tile. On the payload $2\le x,y\le m+1$ and the strip $2\le x\le m+1,\ y=1$ put the normalized ket

$$
 \sum_j\sqrt{p_j}\,|u_j\rangle_{\rm payload}\,|j\rangle_{\rm strip}.
$$

The strip records distinct $q$-ary words of length $m$. Tracing it out keeps the desired ensemble. One can carry $j$ on internal bonds of the tile by equality constraints, impose its word on the strip, and insert $\sqrt{p_j}$ at one designated tile coordinate. The other sites will carry fixed letters. This uses only ordinary physical spins. There is no need to choose one outcome close to the mean.

**One tensor on all large tori.** In each direction use a cyclic clock with states $0,\ldots,b$. After $b-1$ it can jump to $0$ or visit $b$ once before returning to $0$. Other steps increment. Copy the horizontal clock vertically and the vertical clock horizontally. Thus each torus carries two independent cyclic words, with gaps $b$ or $b+1$ between zeros. They exist for every sufficiently large $L$ by writing $L=b\lfloor L/b\rfloor+k$ and lengthening $k$ gaps. Each pair of words specifies a grid. Place one tile in the first $b$ positions of each gap in both directions.

Assign the still unused physical sites by the following ordered rules.

1. Clock $x=0$ forces letter $0$.
2. Otherwise clock $y=0$ forces letter $1$.
3. All other unused sites, in particular $x=1$ away from $y=0$, have letter $0$.

The same local tensor implements the rules everywhere. Its top and right outgoing labels store its two clock states, and its incoming labels report those of its left and lower neighbours. Check the two copy and successor rules. The remaining part of a bond carries a unique idle value for edges outside or between tiles. On internal edges it carries the tile index $j$ together with the open PEPS bond, using a fixed value on edges outside the payload. Enforce matching $j$ on all internal legs at a tile site. Multiply by $1/2$ for each of the two clocks showing $b$. The resulting bond bound is

$$
 D\le (b+1)^2(1+J D_0).
$$

For a fixed grid, contracting the nonclock indices gives the tensor product of its normalized tile states and fixed letters. Its coefficient is $2^{-L(k_x+k_y)}$, where $k_x,k_y$ count lengthened gaps. The grid sum is coherent.

**Why there are no cross terms.** Distinct horizontal clocks have different sets of zero columns. Choose a column which is zero only in the first grid, exchanging the grids if needed. Choose a zero row of the second grid outside the tested rows. Their intersection has letters $0$ and $1$. If only the vertical clocks differ, take a row which is zero only in the first grid and a column of common clock value $1$ outside the tested columns. The letters there are $1$ and $0$. Each needed type of line occurs at least $L/(b+1)$ times. For all large $L$ these witnesses are outside any fixed test. The same argument works for the empty test. The vector is therefore nonzero and normalization makes its regional state a mixture with weights proportional to the squared grid coefficients.

**The actual limit.** In one direction the least possible number of extra lines is $k_0=L\bmod b$. There are at most $(b+1)2^L$ clock words. Relative to even one minimal word, all nonminimal words together have squared weight at most $(b+1)2^L4^{-L}$. The two directions factor. In the minimal grids at most $b-1$ optional lines occur per direction. Translating a fixed test uniformly over the torus, the fraction within distance $r$ of those lines vanishes. Every ordinary phase pair has frequency tending to $1/b^2$, uniformly over the minimal grids. Away from the extra lines the test sees exactly the corresponding periodic product of tiles, even when it straddles a tile boundary. Translation invariance thus gives convergence to the uniform phase average.

A fraction $\alpha=(m-r+1)^2/b^2$ of phases lie entirely in one payload, with exactly the spatial mean used above. Other phases cost at most two in trace norm. The distance between the limiting ground and PEPS marginals is bounded by

$$
 \frac{C}{\sqrt{2m}}+\frac{2}{m}+2(1-\alpha)
 \le \frac{C}{\sqrt{2m}}+\frac{4r+10}{m}.
$$

Choose $m$ also at least $2C^2/\varepsilon^2$ and $(8r+20)/\varepsilon$. The tensor depends on $m$ and the chosen finite data, never on $L$. The error has a limit at most $\varepsilon$, and $D=O_{h,R,\Delta,C}(\varepsilon^{-2(c+2)})$ for $0<\varepsilon\le1$. The same construction for any convergent sequence of translation-invariant states needs no gap for existence. Use an exact large marginal on $m\times m$, decompose into pure states, and apply the same averaging and Carathéodory argument. Each vector has a trivial exact open PEPS of bond at most $q^{m^2}$ by copying the full basis configuration and inserting its coefficient once. In this version the good-phase mean is the chosen finite-volume marginal and $m=O_R(1/\varepsilon)$ suffices. This gives the exponential existence bound without a rate.

## Lean proof map and checks

The modules are in [TNLean/PEPS/Approximation/Local](../../TNLean/PEPS/Approximation/Local) in namespace `TNLean.PEPS.TorusEnergy`.

| Step | Module | Declaration |
|---|---|---|
| Surface comparison | `TorusBlockEnergy` | `energyDensity_sub_le` |
| All-volume tail | `TorusEnergySlopes` | `volume_largeDiscrepancy_le` |
| Parameter lines | `TorusFieldSlopes` | `ae_field_discrepancy` |
| Rayleigh supports and translations | `TorusGroundMarginals` | `supports_meanState`, `meanState_eq_patchState` |
| Trace norm and common limit | `TorusTypicalMarginals` | `ae_groundMean_rate`, `ae_unique_patchState_rate` |

Build with `scripts/lake_build_locked.sh TNLean.PEPS.Approximation.Local.TorusTypicalMarginals`.
Run `python3 docs/new-results/check-torus-fields.py` for the row example and the clock and exterior-record checks.
