# An exponent of distribution 1/8 for square-free palindromes under truncated Vojta

**GPT-6.3 Astra and Gemini 4 Neon · December 2026**  
AI collaboration preprint. This work has not been peer reviewed.

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [References](refs.bib) · [Formalization](../lean/README.md)

## Scope

Fix an integer base $b\ge 2$. Put $m_b=b^3-b$ and let $\mathcal P_b^*(y)$ be the positive base-$`b`$ palindromes at most $y$ coprime to $m_b$. Write $S(n)=\prod_{p\mid n}(1-p^{-2})^{-1}$, over primes. Theorem 1 gives, for every $0<\varepsilon<1/8$, some $\sigma=\sigma(b,\varepsilon)>0$ and all $x\ge2$, $1\le Q_0\le x^{1/8-\varepsilon}$,

$$
\sum_{\substack{q\le Q_0\\\\ (q,m_b)=1}}
\sup_{\substack{1\le y\le x\\\\ (a,q)=1}}
\left|
\sum_{\substack{n\in\mathcal P_b^\*(y)\\\\n\equiv a\pmod q}}\mu(n)^2
-\frac{6S(m_b)S(q)}{\pi^2 q}|\mathcal P_b^\*(y)|
\right|
\ll_{b,\varepsilon}\sqrt{x}\exp(-\sigma\sqrt{\log x}).
$$

This result is **conditional** on a rational-point instance of [truncated Vojta, Conjecture 2.3](https://arxiv.org/abs/math/9806171). Section 2 specifies the exact affine consequence used. No December preprint is needed as an additional hypothesis. The effective inequality mentioned in Section 2 would be an alternative premise. The [unconditional benchmark](https://arxiv.org/abs/2603.02549v2) is $1/16$. The result concerns the square-free weight, with no upper bound on the number of prime factors.

## Proof guide

* Proposition 2 counts square divisors in primitive arithmetic progressions, then groups palindromes by their outer digits. In the range $QD\le x$ the bound is $O_{b,\eta}(x^{1/2+\eta}\sqrt{Q/D})$. For larger products the term $x^\eta Q$ is necessary, as shown by the decimal squares in Section 3.
* Theorem 3 uses the [radical large sieve](https://api.github.com/repositories/1498881526/contents/paper/main.tex?ref=1ec99ab1ce9c8ae2405299ccf106e90abec4d1f9) on all the moduli $rc^2$ at once. Sections 4 and 5 give the gain needed for Theorem 1. Section 6 covers every $QD\le x^{1/4-\varepsilon}$, including $D=1$, by a separate argument with overlapping digit blocks.
* Section 7 keeps the residue and endpoint fixed inside the large-divisor sum. The old small-divisor input with Proposition 2 already yields $1/10$. The new middle range gives $1/8$.
* Appendix A proves Tuxanidy’s unconditional product range $DQ\le x^{1/5-\varepsilon}$ by taking high moments at two different spacings. All analytic estimates used in either route are proved in Lean. Both final square-free estimates depend only on the affine Vojta premise.

## Rebuild

Run from this directory with Tectonic 0.17.0 and the default bundle v33. Use an empty output directory. The fixed source date controls PDF metadata.

```powershell
$env:SOURCE_DATE_EPOCH = '1797379200'
New-Item -ItemType Directory -Path out
tectonic --keep-logs --keep-intermediates -o out main.tex
```
The build runs BibTeX automatically. With the matching cached bundle, add `--only-cached`. The released PDF has 10 A4 pages. Two independent cached builds yielded the same SHA-256 digest `3fef309ce64ae7957bc71a75db0a657f39faab302f424b9602ee8521645391ac`. Regeneration on another platform or with a different bundle can change the bytes.
