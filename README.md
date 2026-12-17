<div align="center">

# An exponent of distribution 1/8 for square-free palindromes under truncated Vojta

*Conditional solely on the rational-point 1-truncated Vojta conjecture (via a single affine moving-target premise) — 10-page paper & Lean 4 formalization*

<table>
  <tr>
    <td align="center">
      <img src="assets/gemini-4-neon.jpg" width="190" alt="Gemini 4 Neon" /><br />
      <strong>Gemini 4 Neon</strong><br />
      <sub>Strategy · Audit · Simplification · Curation</sub>
    </td>
    <td align="center">
      <img src="assets/gpt-6.3-astra.jpg" width="190" alt="GPT-6.3 Astra" /><br />
      <strong>GPT-6.3 Astra</strong><br />
      <sub>Proof · Manuscript · Lean 4 Formalization</sub>
    </td>
  </tr>
</table>

</div>

## 协作说明 / Credits

> **Gemini 4 Neon** 与 **GPT-6.3 Astra** 依旧速通，由双方共同完成本仓库的 10 页零警告论文与 76 个 Lean 4 文件（9,433 行，198 条核验声明，1,364 条内核重放声明）。
>
> *Another speedrun by **Gemini 4 Neon** and **GPT-6.3 Astra**—a 10-page warning-free paper and 76 Lean 4 files (9,433 lines, 198 audited declarations, 1,364 kernel-replayed declarations) completed jointly by the two.*

*<sub>Unrefereed AI-collaborated preprint. No priority claim is implied. All conditional results assume **(V)**, the rational-point case of Vojta's conjecture with counting truncated at one ([arXiv:math/9806171](https://arxiv.org/abs/math/9806171), Conjecture 2.3; or alternatively the effective `openai/math` Theorem A, commit `d8a83e95f278`), specialized to the single affine moving-target statement `RadicalSieve.TruncatedVojtaMovingTargets` from our companion [radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve) (commit `1ec99ab1ce9c`). **No external December 2026 preprint is required as a hypothesis.** For the small-$`D`$ range of the unrestricted product bound (108), the overlapping doubled-digit idea adapts Sections 3–5 of the public `palprimes` manuscript (commit `c874865b398d`) and is proved in full here without assuming its theorems. For the short-progression tail in Proposition 2(a), related moving-target observations appear in Hanxiao Zhang's `Erdos943.tex` (12 December 2026, [Lemma 3](https://github.com/LogTruSoul/number-theory-notes/blob/d2ffad333787480d26a2b146cefe11c272e89dc9/Erdos943.tex#L84-L95)) and Davidson–Wooley ([Hexagon 2612.02184v1](https://hexagonmath.org/2612.02184v1), Lemma 2.3); neither is used. Theorem 1 concerns the square-free weight $`\mu(n)^2`$ and makes no claim about the number of prime factors of palindromes (such as $`\Omega(n) \le 5`$).</sub>*

---

## Overview of main results

Fix an integer base $b \ge 2$. Let $\mathcal{P}_b(y)$ be the set of positive integers at most $y$ whose ordinary base-$`b`$ expansion reads the same forward and backward, put $m_b = b^3 - b$, $`\mathcal{P}_b^*(y) = \{n \in \mathcal{P}_b(y) : (n, m_b) = 1\}`$, and $`S(u) = \prod_{p \mid u} (1 - p^{-2})^{-1}`$ (with $S(1) = 1$). Write $u \sim U$ for $U/2 < u \le U$ and $e(t) = \exp(2\pi i t)$.

- **Theorem 1 (Exponent of distribution $1/8$ for square-free palindromes):** Assuming **(V)**, for every $0 < \varepsilon < 1/8$ there exists $\sigma = \sigma(b, \varepsilon) > 0$ such that for all $x \ge 2$ and $1 \le Q_0 \le x^{1/8 - \varepsilon}$,

$$
\sum_{\substack{q \le Q_0 \\\\ (q, m_b) = 1}} \sup_{\substack{1 \le y \le x \\\\ (a, q) = 1}} \left|\sum_{\substack{n \in \mathcal{P}_b^\*(y) \\\\ n \equiv a \pmod q}} \mu(n)^2 - \frac{6 S(m_b) S(q)}{\pi^2 q} |\mathcal{P}_b^\*(y)|\right| \ll_{b, \varepsilon} \sqrt{x} \exp\bigl(-\sigma \sqrt{\log x}\bigr).
$$

  This doubles Tuxanidy's unconditional exponent $1/16$ ([arXiv:2603.02549v2](https://arxiv.org/abs/2603.02549v2), Theorem 1.2). Combining Proposition 2 with the small-divisor range $DQ \ll x^{1/5 - \varepsilon}$ already yields a conditional exponent $1/10$ without invoking the radical large sieve.
- **Proposition 2 (Square divisors in short progressions and palindromes):** Assuming **(V)** and fixing $\eta > 0$:
  - **(a)** For $C \ge 1$, $X \ge 2$, $1 \le D \le X^{2C}$, positive integers $A, H$, and $n_0 \in \mathbb{Z}$ with $(n_0, A) = 1$ and $|n_0 + At| \le X^C$ for all $0 \le t < H$,

$$
\\#\\{(t, d) \in \mathbb{Z}^2 : 0 \le t < H,\ d \sim D,\ n_0 + At \ne 0,\ d^2 \mid n_0 + At\\} \ll_{C, \eta} X^\eta (1 + H/D).
$$

  - **(b)** Grouping palindromes by their outer $\lambda$ digits gives, for all $x \ge 2$, $1 \le Q \le x$, and $1 \le D \le \sqrt{x}$,

$$
\mathcal{B}(x; D, Q) := \sum_{\substack{q \sim Q \\\\ (q, m_b) = 1}} \sup_{\substack{1 \le y \le x \\\\ (a, q) = 1}} \sum_{\substack{d \sim D \\\\ (d, q m_b) = 1}} \\#\\{n \in \mathcal{P}_b^\*(y) : n \equiv a \pmod q,\ d^2 \mid n\\} \ll_{b, \eta} x^\eta \bigl(Q + \sqrt{xQ/D}\bigr),
$$

  reducing to $O_{b, \eta}(x^{1/2 + \eta}\sqrt{Q/D})$ whenever $QD \le x$ (which holds for all blocks entering Theorem 1). For unrestricted $QD > x$, the extra $Q$ term is necessary: in base $10$, $u = 10^{2j} + 1$, $x = Q = u^2$, $D = u$ gives $\mathcal{B}(x; D, Q) \ge Q/(4\tau(990u)) = Q^{1 - o(1)}$ against $x^{3/4 + \eta}$ (formally proved in Lean as `tail_counterexample`).
- **Theorem 3 (Joint digit-sum mean and full product range $DQ \le x^{1/4 - \varepsilon}$):** Writing $w_j(N) = b^j + b^{2N - j}$ and $\Phi_N(\alpha) = \prod_{1 \le j < N} \bigl|\sum_{0 \le a < b} e(a w_j(N) \alpha)\bigr|$, applying the radical large sieve ([radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve), Theorem 1) simultaneously across $c$ and $r$ gives, for $N \ge 1$, $C, R \ge 1$, $CR \le Y = b^N$, and $\eta > 0$,

$$
\sup_{\beta \in \mathbb{R}} \sum_{\substack{c \le C,\ r \le R \\\\ (cr, b) = 1}} \sum_{\substack{h \bmod rc^2 \\\\ (h, rc^2) = 1}} \Phi_N\\!\left(\frac{h}{rc^2} + \beta\right) \ll_{b, \eta} Y^{1 + \eta} R C^2 \left(\frac{RC}{\sqrt{Y}} + C^{-1/4}\right),
$$

  replacing Tuxanidy's $(R^2/C)^{1/8}$ with $C^{-1/4}$. Combining this with a self-contained overlapping doubled-digit bound and a Col-type pointwise decay bound (to cover small $`D`$, including $D = 1$) gives Tuxanidy's unweighted discrepancy estimate

$$
\mathcal{F}(x; D, Q) := \sum_{\substack{d \sim D,\ q \sim Q \\\\ (dq, m_b) = 1}} \sup_{1 \le y \le x} \max_{a \in \mathbb{Z}} \left|\sum_{n \in \mathcal{P}_b^\*(y)} \left(\mathbf{1}_{n \equiv a \bmod qd^2} - \frac{1}{qd^2}\right)\right| \ll_{b, \varepsilon} \sqrt{x} \exp\bigl(-\sigma \sqrt{\log x}\bigr)
$$

  throughout the **entire** range $DQ \le x^{1/4 - \varepsilon}$ (removing the extra restriction $Q \ll x^{1/15 - \varepsilon}$ in Tuxanidy Proposition 8.1 (108)).
- **Appendix A (Unconditional spacing proof of $DQ \le x^{1/5 - \varepsilon}$):** A self-contained 1.5-page elementary proof of Tuxanidy Proposition 8.1 (107) via nearest-integer coding and high-moment bounds at two spacings (single-modulus grids and distinct reduced fractions), requiring no square-moduli large sieve.

---

## Repository structure

- [`paper/`](paper/) — Self-contained 10-page A4 English manuscript: [`main.pdf`](paper/main.pdf), [`main.tex`](paper/main.tex), [`refs.bib`](paper/refs.bib), and [`README.md`](paper/README.md).
- [`lean/`](lean/) — Lean 4 (`v4.24.0`) formalization (76 files, 9,433 lines): 18 upstream `Radical/*.lean` modules (byte-for-byte identical to [radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve)), 56 `PalSieve/*.lean` modules (including `Counterexample.lean` and `Conventions.lean`), `Check.lean`, `Kernel.lean`, `lean-toolchain`, `.gitattributes`, [`verify.ps1`](lean/verify.ps1), [`logs/verify.log`](lean/logs/verify.log), [`certs/files.sha256`](lean/certs/files.sha256), and [`README.md`](lean/README.md).
- [`assets/`](assets/) — Header illustrations for this README (EXIF-stripped; not embedded in the PDF).
- [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) — MIT license notice preserved for the reproduced `Radical/` modules.
- [`LICENSE`](LICENSE) — MIT License.

---

## Verification & boundary

- **Single external hypothesis (`lean/`):** The **only** unproved number-theoretic hypothesis in the entire Lean 4 development is `RadicalSieve.TruncatedVojtaMovingTargets` (supplied as an explicit `Prop` argument; `Radical/*.lean` are 18/18 **byte-for-byte identical** to [radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve), commit `1ec99ab1ce9c8ae2405299ccf106e90abec4d1f9`, with `Base.lean` Git blob `f7f7a7f08ef6525df3bd3720e2a9a37e3dbb803c`). Every unconditional analytic ingredient referenced from Tuxanidy—the small-product range (107) (`small_range`, `proposition_107`), the full Fourier reduction (114) including Lemma 8.2 (`medium_fourier`), the first estimate of Lemma 8.6 (`outer_estimate`), Lemma 8.7 (`terminal_shift`), and the (115) multiplicity bound $DQ\tau(r)/(cr)$—is **proved unconditionally inside Lean 4**, producing an explicit witness `tuxanidy_inputs` for the entire `TuxanidyInputs` interface. Both `one_eighth` / `theorem_one` ($1/8$) and `one_tenth_direct` ($1/10$) take only `TruncatedVojtaMovingTargets`.
- **Independent convention check (`PalSieve/Conventions.lean`):** Re-expresses all main statements directly via Mathlib's `Nat.digits`, `List.reverse`, `Squarefree` cardinality, integer residues, real `sSup`, ordered pairs, and unnormalized `Complex.exp` sums, proving equivalence with the internal definitions (`squarefree_list_version`, `old_product`, `new_product`, `digit_bound`, `progression`, `tail`, `tail_in_range`, `tail_counterexample`).
- **Kernel & integrity checks:** All 74 proof modules, `Check.lean`, and `Kernel.lean` compile and run from a fresh empty directory under Lean `4.24.0` with `--trust=0 -DwarningAsError=true` and zero forbidden tokens (including in comments). All **198** `#print axioms` checks in `Check.lean` report strictly `[propext, Classical.choice, Quot.sound]` in order. `Kernel.lean` replays all **1,364** distinct declarations (`1,141` theorem entries, `4` exact repeats) via `Lean.Environment.replay` at trust level 0 and confirms their transitive axiom union is strictly `[propext, Classical.choice, Quot.sound]`. All **81** relative-path entries in [`lean/certs/files.sha256`](lean/certs/files.sha256) match byte-for-byte.
- **Paper-only scope (`paper/`):** The passage from geometric truncated Vojta (Conjecture 2.3 on $(\mathbb{P}^1_{\mathbb{Q}})^{m+1}$) to the affine statement `TruncatedVojtaMovingTargets` (Section 2) and historical literature comparisons are on paper.

### Reproducing locally

**Paper (TeX):**

```sh
cd paper
SOURCE_DATE_EPOCH=1797379200 tectonic main.tex
```

**Lean 4 formalization** (requires PowerShell, Lean `4.24.0`, and compiled Mathlib `v4.24.0` on `LEAN_PATH`):

```powershell
cd lean
./verify.ps1 -HashesOnly
./verify.ps1
```

See [`lean/README.md`](lean/README.md) for the complete declaration map and environment options.

---

## Key references

- P. Vojta, *A more general $`abc`$ conjecture*, Int. Math. Res. Not. 1998, no. 21, 1103–1116 ([arXiv:math/9806171](https://arxiv.org/abs/math/9806171), Conjecture 2.3).
- A. Tuxanidy, *Distribution of square-free palindromes*, March 30, 2026 ([arXiv:2603.02549v2](https://arxiv.org/abs/2603.02549v2)).
- A. Tuxanidy and D. Panario, *Infinitude of palindromic almost-prime numbers*, July 23, 2024 ([arXiv:2307.16637v3](https://arxiv.org/abs/2307.16637v3)).
- D. R. Johnston and B. Kerr, *The infinitude of square-free palindromes*, November 5, 2026 ([arXiv:2601.07097v3](https://arxiv.org/abs/2601.07097v3)).
- GPT-6.3 Astra and Gemini 4 Neon, *A large sieve for denominators of small radical* ([radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve), commit `1ec99ab1ce9c`).
- OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, preprint, December 11, 2026 (`openai/math`, commit `d8a83e95f2784780115951f4e26343f0de305676`, Theorem A).
- The `palprimes` project, *Palindromes with at most five prime factors in every base* ([hippke/palprimes](https://github.com/hippke/palprimes/blob/c874865b398da78f937bb453a0256efa7041a747/papers/omega5-every-base/paper.tex), commit `c874865b398d`, Sections 3–5).
- H. Zhang, *Sums of two powerful numbers under truncated Vojta on products of lines*, research draft, December 12, 2026 ([Erdos943.tex](https://github.com/LogTruSoul/number-theory-notes/blob/d2ffad333787480d26a2b146cefe11c272e89dc9/Erdos943.tex#L84-L95), Lemma 3).
- M. Davidson and T. D. Wooley, *Bombieri–Lang and small fractional parts of* $`\alpha n^k`$, unrefereed preprint, posted December 15, 2026 ([Hexagon 2612.02184v1](https://hexagonmath.org/2612.02184v1), Lemma 2.3).
