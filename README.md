# Completion of equiangular line systems near the Gerzon bound

**Valjakas Djaljapayan, Zhen-Qi Liao, and Wei-Hsuan Yu**  
Department of Mathematics, National Central University · 15 December 2026

[Read the paper (PDF)](manuscript.pdf) · [LaTeX source](manuscript.tex) · [Lean statements](statements.txt) · [核驗報告（繁體中文）](Verification.zh-TW.md)

How many lines can be missing from a tight equiangular system before a unique completion is no longer guaranteed? For odd $q\ge 3$, put $d_q=q^2-2$ and $D_q=\binom{d_q+1}{2}$. Theorem 1.1 proves that a system of $D_q-k$ real lines in $\mathbb{R}^{d_q}$ with common cosine $1/q$ has a unique completion to $D_q$ lines whenever $0\le k\le L_q$, where

$$
L_q=\begin{cases}
(q^2+1)/2+\mathbf{1}_{3\nmid q} & 3\le q<101,\\
\lfloor 503q^2/1000\rfloor & q\ge101.
\end{cases}
$$

The main Lean entry points are [the unit-vector statement](Maximal.lean#L41), [the completion proof](Full.lean#L238) and [the unrestricted-angle bound](Applications.lean#L48).

## Scope of the formalization

The formalization was developed with OpenAI Codex using Lean 4.19.0 and mathlib v4.19.0. The table links the 29 numbered statements to their Lean counterparts. The 27 results proved in the paper have formal proofs. Some proofs use alternative arguments. The correspondence between the manuscript and the Lean formulations is a mathematical interpretation, and the kernel checks the Lean declarations.

- **Theorem 9.1** is a result of Xu. [Its statement](Citations.lean#L11) is an explicit hypothesis where used. The [combined bounds for both tables](Citations.lean#L44) also assume nonexistence of a tight spherical 5-design in dimension 47. The [positive-density result](Density.lean#L88) is proved independently.
- **Conjecture 11.1** remains open. Lean proves the equivalence of its formulations and the reformulation in Proposition 11.2.
- Proposition 5.3 uses coordinate rings and equations for the Veronese map. The project does not construct a separate mathlib `Scheme` isomorphism. The finite-characteristic results cited from the separate supplement are outside the scope of this repository.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan) and Git, then run these commands in the repository root. The first command downloads the dependencies, builds the proof modules, replays declarations in the Lean kernel, prints theorem types and checks axiom dependencies. The Python checks use only the standard library and require Python 3.8 or later.

```sh
sh verify.sh
python3 check_manuscript.py
python3 check_examples.py
```

The [recorded build](build-log.txt) covers the 67 proof modules imported by [Gerzon.lean](Gerzon.lean). [Kernel replay](kernel-replay.txt) checked 2,943 declarations, including 2,374 theorem declarations with auxiliary results. As recorded in the log, the replay excludes unsafe or partial non-theorem entries. The [axiom audit](axioms-checked.txt) found only `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses are visible in the [printed statements](statements.txt).

The [table checks](manuscript-checked.txt) and [two concrete examples](examples-checked.txt) use exact integer arithmetic. [FixedDimension.lean](FixedDimension.lean) separately illustrates why the passage following Theorem 10.5 in Section 11 uses $d\to\infty$.

To reproduce the PDF, run `pdflatex -no-shell-escape manuscript.tex` three times. [SHA256SUMS](SHA256SUMS) lists the digests of the distributed files.

## Manuscript and Lean correspondence

The first column gives the line in [manuscript.tex](manuscript.tex) at which the statement begins. Section 7 proves Theorem 1.3(i).

|Line|Statement|Lean entry points|
|---:|---|---|
|108|1.1 Completion at the critical dimension|[unitCompletion](Maximal.lean#L41), [completion](Full.lean#L238)|
|122|1.2 Unconditional alternative|[globalAlternative](Applications.lean#L48), [criticalDimension](Applications.lean#L62), [otherDimension](Applications.lean#L54)|
|138|1.3 Completion in a larger space|[ambient_one](HoleScalar.lean#L857), [ambient_large](Plateau.lean#L69)|
|148|1.4 Interval bounds|[intervalOne](DenseInterval.lean#L62), [intervalStrong](DenseInterval.lean#L85)|
|265|2.1 Pairing rank|[pairingRank](Pairing.lean#L66), [nonsingularDimension](Flat.lean#L124)|
|342|2.2 Flat rank bound|[flatRank](Pairing.lean#L72)|
|350|2.3 Successive extraction|[extraction](Polar.lean#L608)|
|436|3.1 Residual tensor|[Critical.exists_residual](Basis.lean#L45), [Residual.tensor](Residual.lean#L110), [Residual.traces](Residual.lean#L229)|
|469|3.2 Integer obstruction|[terminalDeficiency](Critical.lean#L280)|
|502|3.3 Small-deficiency uniqueness|[smallUnique](Lines.lean#L134)|
|530|4.1 Refined completion|[refinedCompletion](Full.lean#L249)|
|570|4.2 Chain of subspaces|[chain](Polar.lean#L393)|
|748|5.1 Support bound for uniqueness|[uniqueness](UniqueTheorem.lean#L656)|
|877|5.2 Overlap and equality|[overlap](Overlap.lean#L43), [largeUnique](CompletionCorollaries.lean#L19), [design](FurtherBounds.lean#L1099)|
|911|5.3 Projective intersection|[finiteReduced](Projective.lean#L179), [projectiveCompletion](Projective.lean#L1075)|
|944|6.1 Absolute and relative bounds|[System.absolute](Geometry.lean#L92), [System.relative](Geometry.lean#L113)|
|957|6.2 Angle localization|[angleRigid](Applications.lean#L12)|
|999|6.3 Two-distance sets|[twoDistance](TwoDistance.lean#L15)|
|1105|8.1 Span rigidity|[spanDimension](Plateau.lean#L52)|
|1378|8.2 Angle localization on intervals|[angleLarge](DenseInterval.lean#L37), [angleSmall](DenseInterval.lean#L44)|
|1433|9.1 Xu's criteria (cited)|[Xu](Citations.lean#L11), [bothTables](Citations.lean#L44)|
|1482|9.2 Positive lower density|[positiveDensity](Density.lean#L88)|
|1517|10.1 Congruence gap|[scalar_congruence_gap](CongruencesReal.lean#L647), [zero_congruence_gap](CongruencesReal.lean#L691)|
|1529|10.2 Rank-one error|[rank_one_matrix](CongruenceConsequences.lean#L145)|
|1716|10.3 Integral rank bound|[integral_rank_eventually](CongruenceSubset.lean#L231)|
|1743|10.4 Subset classification|[subset_eventually](CongruenceSubset.lean#L851)|
|1815|10.5 Covering over residue rings|[covering_quotient](CoveringTheorem.lean#L344)|
|1904|11.1 Strict asymptotic gap (open, equivalence only)|[strictGap](GapEquivalence.lean#L67)|
|1915|11.2 Equivalent window formulation|[windowExplicit](GapEquivalence.lean#L207)|
