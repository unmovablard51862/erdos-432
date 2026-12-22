# Residue classes and gaps in the growth of pairwise coprime sumsets

This Lean 4 project gives a necessary condition for frequent near-linear
growth in [Erdős problem 432](https://www.erdosproblems.com/432).
The main theorem is [gaps_of_defect](CoprimeSums/Stability.lean#L138).
It leaves the full problem open.

**Provenance and review.** A human selected the research problem and
directed the project. OpenAI Codex developed the mathematical arguments,
wrote the Lean proofs and this exposition, and ran the local Lean checks.
This is a research draft. No independent human review or mathematical
priority is claimed. Feedback on the statement, related work, and
independent builds is welcome. See the [AI disclosure](AI_DISCLOSURE.md).

Let $A,B$ be infinite subsets of the naturals. Assume distinct elements of
$A+B$ are pairwise coprime. Write $S(x)$ for the number of distinct sums
in $[1,x]$ and $L(x)$ for the binary length of $8x$, with $L(0)=1$.
The upper bounds allow zero in either summand and allow repeated representations.

## When must large values of S leave long gaps?

Fix a prime $p$. Write $U_p$ for the residues of $-A$ and $V_p$ for the
residues of $B$. Count a class as an error if it belongs to both sets
or to neither. Let $e_p$ be the number of these errors. Define

$$
D_p=\left|1-\frac{2|U_p|}{p}\right|+\frac{e_p}{p}.
$$

The definitions [negClasses](CoprimeSums/Stability/Classes.lean)
and [unsplit and defect](CoprimeSums/Stability/Defect.lean) use the entire
infinite sets. No cutoff occurs in $D_p$.

**[gaps_of_defect](CoprimeSums/Stability.lean#L138).**
If $\sum_{p\ \mathrm{prime}} D_p/p$ diverges, then for every fixed pair
of natural numbers $k,r$ there are arbitrarily large $y$ such that

$$
S(x)L(x)^k < x \qquad
\text{for every } x\ge y \text{ with } L(x)\le L(y)^r .
$$

For $r>1$ these windows extend far beyond any fixed power of $y$.
Equivalently, [summable_defect](CoprimeSums/Stability.lean#L121) proves
convergence if every sufficiently late window contains a large value.
This includes an eventual lower bound $S(x)\ge x/L(x)^k$.
One can swap $A$ and $B$ to control the other side.
The result leaves open whether a pair satisfying the convergence condition
can attain this lower bound. It gives no general obstruction to a
uniform square-root lower bound.

### Proof outline

1. [Balance](CoprimeSums/Upper.lean) places both sample sizes within
   logarithmic factors of $\sqrt{x}$ at a large value of $S(x)$.
2. [Collision](CoprimeSums/Stability/Collision.lean) charges coincidences
   modulo $p$ to the prime divisors of nonzero differences.
   [Primes](CoprimeSums/Stability/Primes.lean) bounds the sum of
   $(\log p)/p$ up to $z$ between $\log z-3$ and $\log z+2$.
3. [Split](CoprimeSums/Stability/Split.lean) compares sampled frequencies
   with $2/p$ on $U_p$ and on its complement, respectively.
   If a class occurs on both sides, fixing one summand leaves at most
   one possible other summand in that class. This controls errors even
   when a single sum has many representations.
4. [Permanent errors](CoprimeSums/Stability.lean#L51) satisfy
   $\sum_{p\le z}(\log p)D_p^2/p\le 4((5k+58)\log L(x)+29)$
   at sufficiently large peaks whenever $z^4\le x$.
5. [Series](CoprimeSums/Stability/Series.lean) cuts the primes at
   $2^{4^n}$. The window hypothesis bounds each successive contribution
   to $\sum_p D_p/p$ by a constant times $(n+2)/2^n$.

## Other checked results

| Lean declaration | Content |
| --- | --- |
| [rectangle_bound](CoprimeSums/Stability.lean#L26) | For counts $a,b$ on any closed intervals of positive integer lengths $x,y$, one has $ab\min(a,b)^2\le e^{24}xy$. |
| [sparse_side](CoprimeSums/Upper.lean) | Every summand has at most $x/L(x)^k$ points in any interval of length $x$ for each fixed $k$ and all sufficiently large $x$. |
| [dominates_subpower](CoprimeSums/Uniform/AllScales.lean) | For any natural-valued $f$ with $f(x)^d\le x$ eventually for each fixed $d$, one fixed pair has $S(x)\ge f(x)$ eventually. |
| [theta_of_doubling](CoprimeSums/Uniform/AllScales.lean) | If such an $f$ is unbounded, nondecreasing and has bounded doubling ratio, $S(x)=\Theta(f(x))$ is attainable. |
| [power_peaks and power_many](CoprimeSums/Power.lean) | One pair has $x\le S(x)^{100001}$ at arbitrarily large cutoffs. The stronger list version tests a prescribed family of finite lists. It gives no bound on gaps. |

The lower-bound constructions also ensure uniqueness of representations.
Different existence theorems may select different pairs.
[dyadic_many](CoprimeSums/Rates.lean) is **conditional** on an explicit
[GroupedSieve](CoprimeSums/Grouped.lean) hypothesis about weights on primes.
None of the unconditional results above requires that hypothesis.

## Checking the source

The toolchain and mathlib are pinned to 4.35.0. The [Lake manifest](lake-manifest.json) records the dependency revisions. In a standard Lean
environment run the following commands in this directory.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) lists the axioms of the principal theorems.
The expected list is `propext`, `Classical.choice` and `Quot.sound`.
An explicit hypothesis on a conditional theorem is part of its type and
does not appear as an additional axiom. The local verification used the
Nix-packaged Lean and mathlib directly, single-threaded.

## Context and attribution

[Basic.lean](CoprimeSums/Basic.lean) adapts the counting function and
formulation from [Formal Conjectures, problem 432](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/432.lean).
Copyright 2026 The Formal Conjectures Authors. The adapted material
is covered by the [Apache License 2.0](licenses/Apache-2.0.txt).
`IsAnswer` is a predicate specifying the open classification.

For comparison, [Cinna Davis's construction](https://itsdavis.com/solved-conjectures/docs/research-results/straus-coprime-sumset/)
addresses subpower growth at every cutoff. The
[Asaka-Astronage manuscript](https://github.com/Asaka-Astronage/erdos-432/blob/main/PAPER_EN.md)
uses the grouped sieve approach of Tao and Ziegler with estimates from
Polymath8b for a subsequence bound. The conditional branch isolates
related single and double prime estimates. The unconditional
[Rough](CoprimeSums/Rough/Sieve.lean) branch uses integers without
small prime factors. The proofs here do not assume a proposed inverse
large sieve theorem. No priority or novelty claim is made.

## License and credit

Human contributor and maintainer — Anonymous.

The original contributions are released under [the Unlicense](LICENSE).
Adapted material from The Formal Conjectures Authors retains its
[Apache 2.0 terms](licenses/Apache-2.0.txt) and attribution.
See [AI disclosure](AI_DISCLOSURE.md) for the role of OpenAI Codex.
