# Frustration-free ground states at matrix-multiplication cost, universal chain gap bound, and LVV exponent

## 1. Statement and scope

Consider a nearest-neighbour spin chain $H = \sum_{i=0}^{n-2} h_i$ on $n \ge 2$
sites of local dimension $q \ge 2$ with local terms $0 \le h_i \le \mathbf{1}$.
This note records three enhancements and corrections to the area-law and
one-dimensional ground-state algorithms of Arad, Landau, Vazirani and
Vidick [1] and Landau, Vazirani and Vidick [2].

### 1.1 Unique frustration-free ground states in time $n^{1+o(1)} M(n)$

Suppose $H$ is frustration free with a unique normalized ground state $\Gamma$
and spectral gap at least $\gamma > 0$. Let $M(b)$ denote the cost of
multiplying two $b \times b$ matrices, with $M(b) \le C_M b^\omega$ for some
$\omega \ge 2$ and $C_M \ge 1$.

**Theorem 1 (matrix-multiplication cost for superpolynomially small errors).**
Fix $q \ge 2$, $\gamma > 0$, $C_\delta \ge 0$, $1 \le a < 3/2$, $\omega \ge 2$,
$C_M \ge 1$, and $\varepsilon > 0$. There exist constants
$C_{\mathrm{out}}, C_{\mathrm{cost}} > 0$ such that for every $n \ge 2$, every
frustration-free chain as above, and every accuracy $0 < \delta < 1$ satisfying

$$
\log(1/\delta) \le C_\delta \log^a(n + 2),
$$

there is a randomized query program (`relativeRefinementProgram` after the
frustration-free merge tree) which, for every valid oracle and every matrix
multiplication cost function $M(b) \le C_M b^\omega$, has total declared cost
at most $C_{\mathrm{cost}} (n + 2)^{1 + \omega + \varepsilon}$ (that is,
$n^{1+o(1)} M(n)$ for $M(n) = n^\omega$) and outputs with probability strictly
greater than $1 - 1/n$ a unit open-boundary matrix product state $z$ of bond
dimension at most $C_{\mathrm{out}} (n + 2)^{1 + \varepsilon}$ with
$|\langle z, \Gamma \rangle| \ge 1 - \delta$.

* For $a = 1$, this covers every inverse-polynomial accuracy
  $\delta \ge C_\delta^{-1} (n + 2)^{-p}$, with $p$ entering only the
  constants (`exists_ffRelativeRefinement_success_matMulCost_of_poly`).
* For $1 < a < 3/2$, this includes superpolynomially small accuracies
  $\delta = \exp(-\log^a n) = n^{-\omega(1)}$.

**Analytic counterexample to the unrestricted printed range.** Theorem 6.2
(`t:unique`) of [1] states the bound $O(n^{1+o(1)} M(n))$ for all
$\delta = n^{-\omega(1)}$ without a lower bound on $\delta$. The paper-gap note
[`docs/paper-gaps/alvv16_unique_ground_state_tree.tex`](../paper-gaps/alvv16_unique_ground_state_tree.tex)
constructs a frustration-free two-coloured area-weighted Motzkin chain ($q = 5$)
with a unique ground state and a uniform spectral gap independent of $n$ whose
middle-cut Schmidt spectrum prevents any matrix product state of polynomial
bond dimension $n^C$ from achieving overlap better than
$1 - \exp(-K \log^2 n)$. Hence the unrestricted $\delta = n^{-\omega(1)}$
assertion fails for every $\delta = \exp(-\log^a n)$ with $a > 2$. The gap
between $a < 3/2$ (proved) and $a > 2$ (refuted analytically, not yet
formalized) remains open.

### 1.2 Universal gap bound $\gamma \le 2$ for nearest-neighbour chains

**Theorem 2 (sharp universal gap bound).** Let $H = \sum_{i=0}^{L-2} h_i$ be
any nearest-neighbour chain with $0 \le h_i \le \mathbf{1}$, least spectral
value $\mu$, and a second spectral value $\nu > \mu$ such that
$\operatorname{spec}(H) \subseteq \{\mu\} \cup [\mu + \gamma, \infty)$. Then

$$
\gamma \le 2,
$$

independently of the chain length $L$, local dimension $q$, and ground-space
degeneracy $r$, and **without assuming frustration freeness**. The bound is
attained on three qubits by the frustration-free interaction
$h_0 = h_1 = \mathbf{1} \otimes |1\rangle\langle 1| \otimes \mathbf{1}$
(spectrum $\{0, 2\}$).

Consequently, replacing the clipped gap $g = \min(\gamma, 1)$ by the uncapped
gap $\gamma$ in all ALVV degenerate-ground-space area-law, fixed-cut, global
MPS, and orthonormal-MPS-basis bounds costs only a factor of $2$ in the
universal constants—eliminating the previous $\max(\gamma, 1) \le
1 + \log r / \log q$ degeneracy factor and the frustration-free restriction.

### 1.3 Sharp constant-cut bond growth and LVV Theorem 1 exponent

**Theorem 3 (LVV Theorem 1 running-time exponent).** For a finite-range chain
of range $R$, local dimension $q \ge 2$, local strength $J \ge 0$, unique
ground state, and gap $\Delta > 0$, the constant-cut bond dimension obeys

$$
\log B_\delta \le K \Bigl((1 + J/\Delta)\log^3 q
  + \sqrt{1 + J/\Delta}\,\log q\,\log(1/\delta)\Bigr)
$$

for $0 < \delta \le 1/2$, with no $\log(1/\Delta)$ factor and only a square-root
dependence on $1/\Delta$ multiplying $\log(1/\delta)$. Propagated through the
Gaussian-filter query program (`groundStateProgram`) for nearest-neighbour
chains ($0 \le h_i \le \mathbf{1}$, gap $\varepsilon > 0$), this yields a
universal constant $K \ge 0$ such that for every valid oracle and every
$0 < \eta \le 1$, the program outputs a unit MPS $\psi$ with
$|\langle \Gamma, \psi \rangle| \ge 1 - \eta$, bond dimension at most
$(n/\eta)^{c(d,\varepsilon)}$, and total declared cost at most
$(n/\eta)^{c(d,\varepsilon)}$ where $c(d, \varepsilon) =
\exp(K \log^3 d / \varepsilon)$, independent of the ground energy.

## 2. Mechanisms and relation to earlier work

1. **Three repairs to ALVV Theorem 6.2 (`t:unique`) [1].**
   * *Filter step:* The printed final step of [1, Figure 1] alternates
     $K = \mathbf{1} - H/\|H\|$ with trimming for
     $\tau = 10\|H\|\gamma^{-1}\log(1/\delta)$ rounds; because $\|H\| = \Theta(n)$
     even for $h_i = \mathbf{1} - |00\rangle\langle 00|$, this takes
     $\Theta(n \log(1/\delta))$ rounds and costs $n^{2+o(1)} M(n)$ rather than
     $n^{1+o(1)} M(n)$. Replacing $K$ by the two-layer detectability operator
     $K = \prod_{i\text{ odd}}(\mathbf{1}-Q_i)\prod_{i\text{ even}}(\mathbf{1}-Q_i)$
     (operator Schmidt rank $\le q^2$, contraction $\le 4/(4+\gamma)$) cuts the
     round count to $O(\log(1/\delta))$.
   * *Relative trimming:* Fixed-radius trimming inflates the bond dimension by
     $\delta^{-2}$, restricting $n^{1+o(1)} M(n)$ to $\delta = n^{-o(1)}$
     (`FFDetectabilityCost.lean`). Starting from the constant-accuracy ($1/8$)
     vector and choosing the trimming threshold $\xi \propto \sigma / \sqrt{D(n+1)}$
     proportional to the current excitation distance $\sigma$ keeps the Schmidt
     rank bounded by $D(1 + O(n))$ at every round, so $\delta$ enters the bond
     dimension only through the reference MPS bond $D$.
   * *Frustration-free area-law reference:* Using the frustration-free area law
     [3] ($D = \exp(\tilde{O}(\log^{2/3}(n/\delta)))$) instead of the general
     gapped area law ($\log^{3/4}$) extends the $n^{1+o(1)} M(n)$ accuracy range
     from $a < 4/3$ to $a < 3/2$.
   * *Merge-round parity:* When $c = \lceil \log_{\mathcal{D}} s \rceil$ is odd
     and $s < \mathcal{D}^c$, no integer $j$ satisfies both
     $\mathcal{D}^{2j} \le \mathcal{D} s$ and $s \le \mathcal{D}^{2j}$
     (`merge_rounds_lt_of_odd`); using the half-scale frustration-free family
     of cardinality at most $\mathcal{D}$ for $c$ rounds attains the printed
     node dimension $\mathcal{D} s^2$ for every parity.
2. **Bond-removal interlacing proof of $\gamma \le 2$.** Removing bond $m$
   splits $H - h_m = A_m + B_m$ across disjoint regions, so
   $t_m = \max\operatorname{spec}(A_m) + \min\operatorname{spec}(B_m)$ lies in
   $\operatorname{spec}(H - h_m) \subseteq (-\infty, \mu] \cup [\mu+\gamma-1, \infty)$
   by Weyl monotonicity ($H - \mathbf{1} \le H - h_m \le H$). Since
   $t_{m+1} \le t_m + 1$ and $t_0 \le \mu$, assuming $\gamma > 2$ traps
   $t_m \le \mu$ inductively for all $m$, contradicting
   $t_{L-1} = \max\operatorname{spec}(H) \ge \nu > \mu$.
3. **LVV Theorem 1 exponent [2].** Combining the logarithm-free area law
   (`LogarithmicAreaLaw.lean`) with the Gaussian-filter query program avoids
   both the ground-energy dependence of the original power sampler and the
   extra $\log(1/\Delta)$ factor, matching the printed exponent
   $2^{O(\log^3 d / \varepsilon)}$ of [2, Theorem 1] (with the degree of
   $1/\eta$ recorded in
   [`docs/paper-gaps/lvv13_cost_model.tex`](../paper-gaps/lvv13_cost_model.tex)).

## 3. Formal statements

* **Matrix-multiplication cost and relative-trimming refinement (Theorem 1):**
  [`TNLean.MPS.AreaLaw.ALVV.exists_ffRelativeRefinement_success_matMulCost`](../../TNLean/MPS/AreaLaw/LowEnergyAlgorithm/QueryProgram/FFRelativeRefinementCost.lean),
  [`TNLean.MPS.AreaLaw.ALVV.exists_ffRelativeRefinement_success_matMulCost_of_poly`](../../TNLean/MPS/AreaLaw/LowEnergyAlgorithm/QueryProgram/FFRelativeRefinementCost.lean),
  [`TNLean.MPS.AreaLaw.ALVV.exists_ffDetectability_success_matMulCost`](../../TNLean/MPS/AreaLaw/LowEnergyAlgorithm/QueryProgram/FFDetectabilityCost.lean),
  [`Entropy.norm_inner_sub_trimmed_le`](../../TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTrimming/RelativeTrimming.lean),
  [`Entropy.schmidtRank_cutVector_trimmed_le_add`](../../TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTrimming/RelativeTrimming.lean),
  [`TNLean.MPS.AreaLaw.ALVV.exists_ff_isOpenMPS_reference_subspace`](../../TNLean/MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FFReferenceVector.lean),
  [`TNLean.MPS.AreaLaw.ALVV.merge_rounds_lt_of_odd`](../../TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/MergeRounds.lean).
* **Universal chain gap bound $\gamma \le 2$ (Theorem 2):**
  [`TNLean.MPS.AreaLaw.ALVV.gap_le_two`](../../TNLean/MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround/GapAtMostTwo.lean),
  [`TNLean.MPS.AreaLaw.ALVV.exists_frustrationFree_bondInteraction_gap_two`](../../TNLean/MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround/GapAtMostTwo.lean),
  [`TNLean.MPS.AreaLaw.exists_physical_dg_orthonormal_mps_basis_uncapped`](../../TNLean/MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround/DGOrthonormalMPSBasis.lean).
* **Constant-cut bond growth and LVV Theorem 1 exponent (Theorem 3):**
  [`TNLean.MPS.AreaLaw.exists_log_constantCutBond_le_add`](../../TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/ConstantCutBondGrowth.lean),
  [`TNLean.MPS.AreaLaw.exists_constant_bond_overlap`](../../TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/ConstantCutBondGrowth.lean),
  [`TNLean.MPS.AreaLaw.isCostSize_groundStateCostBound`](../../TNLean/MPS/AreaLaw/GroundStateAlgorithm/QueryProgram/CostExponent.lean),
  [`TNLean.MPS.AreaLaw.exists_theorem_one_exponent_of_valid`](../../TNLean/MPS/AreaLaw/GroundStateAlgorithm/QueryProgram/CostExponent.lean).

See also [`docs/paper-gaps/alvv16_unique_ground_state_tree.tex`](../paper-gaps/alvv16_unique_ground_state_tree.tex),
[`docs/paper-gaps/alvv16_approximation_parameters.tex`](../paper-gaps/alvv16_approximation_parameters.tex),
and [`docs/paper-gaps/lvv13_cost_model.tex`](../paper-gaps/lvv13_cost_model.tex).

## References

1. I. Arad, Z. Landau, U. Vazirani and T. Vidick, *Rigorous RG algorithms and
   area laws for low energy eigenstates in 1D*, *Commun. Math. Phys.* **356**,
   65–105 (2017), [arXiv:1602.08828](https://arxiv.org/abs/1602.08828).
2. Z. Landau, U. Vazirani and T. Vidick, *A polynomial time algorithm for the
   ground state of one-dimensional gapped local Hamiltonians*, *Nature Physics*
   **11**, 566–569 (2015), [arXiv:1307.5143](https://arxiv.org/abs/1307.5143).
3. I. Arad, A. Kitaev, Z. Landau and U. Vazirani, *An area law and
   sub-exponential algorithm for 1D systems*,
   [arXiv:1301.1162](https://arxiv.org/abs/1301.1162) (2013).
