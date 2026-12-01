# Notice for the `Papers/` directory

This directory contains the arXiv LaTeX sources of the papers whose results
TNLean formalizes. They are included as reference material for the
formalization, either with the permission of their authors or under the public
license recorded below. Copyright in these works remains with their authors
and, where applicable, their publishers.

**The paper source files are not covered by the repository's license.** The
top-level `LICENSE` (Apache License 2.0) applies to the Lean code, the blueprint,
and the other original content of this repository, including this notice; it
does not apply to the paper source files. Vendored files whose arXiv license is
`non-exclusive-distrib 1.0` or `assumed 1991-2003` are present under author
permissions specific to this repository; the arXiv licenses alone grant no
downstream redistribution right, and that permission is not inferred for
additional works. Entries marked link only carry no such permission: their
arXiv license is recorded for reference, and their files are not redistributed.
Entries marked `CC BY 4.0` are redistributed under the linked
Creative Commons license. The version of record for each paper is the arXiv
posting or the journal publication.

## Sources used by the MPU audits

| Exact source | Title | Authors | Source file | Availability and license |
|---|---|---|---|---|
| [arXiv:1706.07329v2](https://arxiv.org/abs/1706.07329v2) | A generalization of the injectivity condition for Projected Entangled Pair States | András Molnár, Yimin Ge, Norbert Schuch, J. Ignacio Cirac | `cornerproblem.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:2203.12563v3](https://arxiv.org/abs/2203.12563v3) | Classifying phases protected by matrix product operator symmetries using matrix product states | José Garre-Rubio, Laurens Lootens, András Molnár | `REsubmission.tex` | Vendored at `Papers/2203.12563/REsubmission.tex`; [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| [arXiv:2308.05151v3](https://arxiv.org/abs/2308.05151v3) | Lieb-Schultz-Mattis anomalies as obstructions to gauging (non-on-site) symmetries | Sahand Seifnashri | `LSMcocycle.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:2405.00439v2](https://arxiv.org/abs/2405.00439v2) | Fractional domain wall statistics in spin chains with anomalous symmetries | José Garre-Rubio, Norbert Schuch | `MPU-DW.tex` | Vendored at `Papers/2405.00439/MPU-DW.tex`; [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |

The link-only sources are not redistributed by TNLean. Their source coordinates
refer to the named file in the linked exact arXiv version.

## Sources used by the matrix product operator examples

These sources are not vendored. Lean docstrings, paper-gap notes, and blueprint
comments cite them by file and line range as `References/<arXiv ID>/...`. The
`References/` directory is a local, non-distributed mirror of the arXiv source
of the exact version linked below; it is excluded from the repository by
`.gitignore`. A reader reproduces a cited line range by downloading the arXiv
source of that version and opening the named file.

| Exact source | Title | Authors | Mirrored file | Availability and license |
|---|---|---|---|---|
| [arXiv:1106.4752v2](https://arxiv.org/abs/1106.4752v2) | 2D symmetry protected topological orders and their protected gapless edge excitations | Xie Chen, Zheng-Xin Liu, Xiao-Gang Wen | `References/1106.4752/source/dDSPTmodel.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:1405.0447v2](https://arxiv.org/abs/1405.0447v2) | Symmetries and boundary theories for chiral Projected Entangled Pair States | Thorsten B. Wahl, Stefan T. Haßler, Hong-Hao Tu, J. Ignacio Cirac, Norbert Schuch | `References/1405.0447/resubmit_v05.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:1511.08090v2](https://arxiv.org/abs/1511.08090v2) | Anyons and matrix product operator algebras | Nick Bultinck, Michael Mariën, Dominic J. Williamson, Mehmet B. Şahinoğlu, Jutho Haegeman, Frank Verstraete | `References/1511.08090/AnyonsPEPS.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:1601.07185v1](https://arxiv.org/abs/1601.07185v1) | Topological Defects on the Lattice I: The Ising model | David Aasen, Roger S. K. Mong, Paul Fendley | `References/1601.07185/source/Ising-Defects.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:1610.07849v2](https://arxiv.org/abs/1610.07849v2) | Fermionic Matrix Product States and One-Dimensional Topological Phases | Nick Bultinck, Dominic J. Williamson, Jutho Haegeman, Frank Verstraete | `References/1610.07849/source/FermionicMPS.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:2008.11187v3](https://arxiv.org/abs/2008.11187v3) | Matrix product operator symmetries and intertwiners in string-nets with domain walls | Laurens Lootens, Jürgen Fuchs, Jutho Haegeman, Christoph Schweigert, Frank Verstraete | `References/2008.11187/source/bigpentagon.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:2112.09091v4](https://arxiv.org/abs/2112.09091v4) | Dualities in one-dimensional quantum lattice models: symmetric Hamiltonians and matrix product operator intertwiners | Laurens Lootens, Clement Delcamp, Gerardo Ortiz, Frank Verstraete | `References/2112.09091/source/_Examples.tex`, `References/2112.09091/source/_Hamiltonian.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:2204.02407v3](https://arxiv.org/abs/2204.02407v3) | Higher Gauging and Non-invertible Condensation Defects | Konstantinos Roumpedakis, Sahand Seifnashri, Shu-Heng Shao | `References/2204.02407/source/condensation_draft.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:2307.02534v3](https://arxiv.org/abs/2307.02534v3) | Majorana chain and Ising model -- (non-invertible) translations, anomalies, and emanant symmetries | Nathan Seiberg, Shu-Heng Shao | `References/2307.02534/source/Majoranadraft.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:2504.16985v3](https://arxiv.org/abs/2504.16985v3) | Anomalous matrix product operator symmetries and 1D mixed-state phases | Xiao-Qi Sun | `References/2504.16985/main.tex` | Link only; [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| [arXiv:2509.03600v1](https://arxiv.org/abs/2509.03600v1) | Trading Mathematical for Physical Simplicity: Bialgebraic Structures in Matrix Product Operator Symmetries | Yuhan Liu, András Molnár, Xiao-Qi Sun, Frank Verstraete, Kohtaro Kato, Laurens Lootens | `References/2509.03600/main.tex` | Link only; [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |

## Sources used for the one-dimensional area-law comparison

These sources are not vendored. As in the preceding section, the arXiv license of each
grants no downstream redistribution right, and no author permission has been recorded
for them. Issues and docstrings cite them by file and
line range as `References/<arXiv ID>/...`, a local mirror of the arXiv source
of the exact version linked below, excluded from the repository by
`.gitignore`. A reader reproduces a cited line range by downloading the arXiv
source of that version and opening the named file.

- [arXiv:0705.2024v4](https://arxiv.org/abs/0705.2024v4): M. B. Hastings,
  *An Area Law for One Dimensional Quantum Systems*. Mirrored file
  `References/0705.2024/law16.tex`, with the figure `exp.eps`. Link only;
  [arXiv non-exclusive distribution license 1.0][nonexclusive].
- [arXiv:1307.5143v1](https://arxiv.org/abs/1307.5143v1): Zeph Landau, Umesh
  Vazirani, Thomas Vidick, *A polynomial-time algorithm for the ground state of
  1D gapped local Hamiltonians*. Mirrored file `References/1307.5143/algo53.tex`,
  with the bibliography `algo53.bbl`. Link only;
  [arXiv non-exclusive distribution license 1.0][nonexclusive].
- [arXiv:1301.1162v1](https://arxiv.org/abs/1301.1162v1): Itai Arad, Alexei Kitaev,
  Zeph Landau, Umesh Vazirani, *An area law and sub-exponential algorithm for 1D
  systems*. Mirrored file `References/1301.1162/1dfrustrated34.tex`, with the
  bibliography `1dfrustrated34.bbl` and the figure `1dline.pdf`. Link only;
  [arXiv non-exclusive distribution license 1.0][nonexclusive].
- [arXiv:1602.08828v2](https://arxiv.org/abs/1602.08828v2): Itai Arad, Zeph Landau,
  Umesh Vazirani, Thomas Vidick, *Rigorous RG algorithms and area laws for low
  energy eigenstates in 1D*. Mirrored file `References/1602.08828/local_alg_arxiv_v2.tex`,
  with the bibliography `local_alg_arxiv_v2.bbl` and the figures `rg1step.pdf`,
  `rgtree.pdf` and `transmission.pdf`. Link only;
  [arXiv non-exclusive distribution license 1.0][nonexclusive].
- [arXiv:cond-mat/0508554v3](https://arxiv.org/abs/cond-mat/0508554v3): M. B. Hastings,
  *Solving Gapped Hamiltonians Locally*, Phys. Rev. B 73, 085115 (2006). Mirrored file
  `References/cond-mat_0508554/proj3new.tex`, with the figures `figAct.eps` and
  `figIt.eps`. Link only;
  [arXiv non-exclusive distribution license 1.0][nonexclusive].
- [arXiv:0705.0292v2](https://arxiv.org/abs/0705.0292v2): Norbert Schuch, Michael M. Wolf,
  Frank Verstraete, J. Ignacio Cirac, *Entropy scaling and simulability by Matrix Product
  States*, Phys. Rev. Lett. 100, 030504 (2008). Mirrored file
  `References/0705.0292/paper_v2.tex`, with the figure `map.eps`. Link only; arXiv lists
  the license as assumed 1991-2003.

[nonexclusive]: https://arxiv.org/licenses/nonexclusive-distrib/1.0/

## Other paper sources in this directory

| arXiv ID | Title | Authors | arXiv license |
|---|---|---|---|
| [quant-ph/0405174](https://arxiv.org/abs/quant-ph/0405174) | Reversible Quantum Cellular Automata | B. Schumacher, R. F. Werner | assumed 1991-2003 |
| [quant-ph/0608197](https://arxiv.org/abs/quant-ph/0608197) | Matrix Product State Representations | D. Pérez-García, F. Verstraete, M. M. Wolf, J. I. Cirac | assumed 1991-2003 |
| [0802.0447](https://arxiv.org/abs/0802.0447) | String Order and Symmetries in Quantum Spin Lattices | D. Pérez-García, M. M. Wolf, M. Sanz, F. Verstraete, J. I. Cirac | assumed 1991-2003 |
| [0909.5347](https://arxiv.org/abs/0909.5347) | A quantum version of Wielandt's inequality | M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac | non-exclusive-distrib 1.0 |
| [1001.3807](https://arxiv.org/abs/1001.3807) | PEPS as ground states: degeneracy and topology | N. Schuch, I. Cirac, D. Pérez-García | non-exclusive-distrib 1.0 |
| [1010.3732](https://arxiv.org/abs/1010.3732) | Classifying quantum phases using MPS and PEPS | N. Schuch, D. Pérez-García, I. Cirac | non-exclusive-distrib 1.0 |
| [1210.6613](https://arxiv.org/abs/1210.6613) | Frustration free gapless Hamiltonians for Matrix Product States | C. Fernández-González, N. Schuch, M. M. Wolf, J. I. Cirac, D. Pérez-García | non-exclusive-distrib 1.0 |
| [1606.00608](https://arxiv.org/abs/1606.00608) | Matrix Product Density Operators: Renormalization Fixed Points and Boundary Theories | J. I. Cirac, D. Pérez-García, N. Schuch, F. Verstraete | non-exclusive-distrib 1.0 |
| [1708.00029](https://arxiv.org/abs/1708.00029) | Irreducible forms of Matrix Product States: Theory and Applications | G. De las Cuevas, J. I. Cirac, N. Schuch, D. Pérez-García | non-exclusive-distrib 1.0 |
| [1804.04964](https://arxiv.org/abs/1804.04964) | Normal projected entangled pair states generating the same state | A. Molnár, J. Garre-Rubio, D. Pérez-García, N. Schuch, J. I. Cirac | non-exclusive-distrib 1.0 |
| [1903.09439](https://arxiv.org/abs/1903.09439) | Mathematical open problems in projected entangled pair states | J. I. Cirac, J. Garre-Rubio, D. Pérez-García | non-exclusive-distrib 1.0 |
| [2011.12127](https://arxiv.org/abs/2011.12127) | Matrix Product States and Projected Entangled Pair States: Concepts, Symmetries, and Theorems | J. I. Cirac, D. Pérez-García, N. Schuch, F. Verstraete | non-exclusive-distrib 1.0 |
| [2502.20257](https://arxiv.org/abs/2502.20257) | Symmetry defects and gauging for quantum states with matrix product unitary symmetries | A. Franco-Rubio, A. Bochniak, J. I. Cirac | non-exclusive-distrib 1.0 |
