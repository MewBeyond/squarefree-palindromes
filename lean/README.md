# Lean verification of the square-free palindrome estimates

[Paper](../paper/main.pdf) · [Statements and checks](Check.lean) · [Verifier](verify.ps1) · [Transcript](logs/verify.log) · [File hashes](certs/files.sha256)

For any integer base $b\ge 2$, the square-free estimates at $1/8$ and $1/10$ are **conditional**. Both take the single number-theoretic premise `RadicalSieve.TruncatedVojtaMovingTargets`. The unweighted product estimate at $1/5$ is proved unconditionally. These results concern the palindromes coprime to $m_b=b^3-b$.

## Read the statements

Names below are in `PalSieve` unless qualified. In the table, `hV` denotes the affine moving-target premise and `hA` denotes `RadicalEstimate`, proved by `sieve_input hV`. The base assumption `hb` is $2\le b$.

| Result | Declaration | Input beyond parameter ranges |
| --- | --- | --- |
| Theorem 1 with integer residues and real endpoints | [`theorem_one`](PalSieve/Suprema.lean) | `hV` |
| Square-free levels $1/8$ and $1/10$ | [`one_eighth`](PalSieve/Fourier.lean), [`one_tenth_direct`](PalSieve/Fifth.lean) | `hV` |
| Proposition 2(a), including signed values and omission of zero | [`progression_tail`](PalSieve/Short.lean) | `hV` |
| Proposition 2(b), general bound and specialization to $QD\le x$ | [`palindrome_tail`, `palindrome_tail_product`](PalSieve/Tail.lean) | `hV` |
| Necessity of the extra term for unrestricted $QD$ | [`tail_obstruction`](PalSieve/Counterexample.lean) | None |
| Theorem 3, uniformly in a real shift and with its supremum | [`joint_digits`](PalSieve/Joint.lean), [`theorem_three`](PalSieve/Ranges.lean) | `hA` |
| Full product range $DQ\le x^{1/4-\varepsilon}$, including $D=1$ | [`full_product`](PalSieve/Fourier.lean), [`extended_108`](PalSieve/Ranges.lean) | `hA` |
| Product range $DQ\le x^{1/5-\varepsilon}$ | [`small_range`](PalSieve/Fifth.lean), [`proposition_107`](PalSieve/Ranges.lean) | None |

[`Radical/Base.lean`](Radical/Base.lean) states the exact hypothesis of Section 2. For each $m\ge4$ the constant and the nonzero exceptional polynomial are chosen before the primitive integer pairs. [`admissible_unbounded`](Radical/Domain.lean) exhibits points of arbitrarily large height off any such polynomial. The geometric conjecture and its specialization to this affine statement lie outside the formalization. No result on effective heights is required.

The 18 modules under [`Radical`](Radical) are byte-for-byte copies of the [radical large sieve sources](https://api.github.com/repositories/1498881526/contents/lean/Radical?ref=1ec99ab1ce9c8ae2405299ccf106e90abec4d1f9) at commit `1ec99ab1ce9c8ae2405299ccf106e90abec4d1f9`. The Git blob of `Base.lean` is `f7f7a7f08ef6525df3bd3720e2a9a37e3dbb803c`. The attributes preserve the original line endings. Keep the [MIT notice](../THIRD_PARTY_NOTICES.md) with these files. [`RadicalSieve.radical_large_sieve`](Radical/Main.lean) proves Theorem A. In [`Spectrum`](PalSieve/Spectrum.lean), `sieve_input` gives its exact form for this project.

## Check the mathematical conventions

[`PalSieve.Conventions`](PalSieve/Conventions.lean) gives the statements in a second notation. Its definitions use lists, cardinalities, real suprema and complex exponential sums directly. These equivalences are also part of the kernel replay.

* `reverse_iff` compares the digit test with reversal of Mathlib's `Nat.digits` list for every positive integer. `exact_error` replaces the squared Möbius weight by the cardinality of the subset satisfying `Squarefree`. `squarefree_list_version` gives both $1/8$ and $1/10$ with this convention.
* `pair_count` identifies the sum in Proposition 2(a) with a set of ordered pairs. `tail_identity`, `tail_in_range` and `tail_counterexample` preserve the order of summation and the supremum in part (b).
* `phi_eq` and `average_eq` expand the normalized digit product and the joint sum. `digit_bound` uses the unnormalized exponential sums with a supremum over real shifts. `old_product` and `new_product` use the digit list in the $1/5$ and $1/4$ product estimates.

## Quantifiers and proof map

The real bound for level $\theta$ is uniform in $x\ge2$ and $1\le Q\le x^{\theta-\varepsilon}$, with positive $\sigma,K$ fixed after $0<\varepsilon<\theta$. Its right side is $K\sqrt{x}\exp(-\sigma\sqrt{\log x})$. The main term uses $S(n)=\prod_{p\mid n}(1-p^{-2})^{-1}$. The weight in `theorem_one` is the square of Mathlib's Möbius function. The definition of `Pal` tests equality at every pair of reflected positions in the ordinary expansion of a positive integer.

* `block D` is $(D/2,D]$ on positive integers. `band m D` further imposes coprimality to $m$. `cut m Q` uses the whole interval $[1,Q]$. [`Suprema`](PalSieve/Suprema.lean) identifies finite maxima with real suprema, including $q=1$. The square-divisor count keeps one residue and endpoint for the entire sum over $d$ at each $q$. The unweighted error allows all residues independently for each pair $(d,q)$, even when $(d,q)>1$.
* [`Mirror`](PalSieve/Mirror.lean), [`Windows`](PalSieve/Windows.lean) and [`Groups`](PalSieve/Groups.lean) handle overlapping outer digits and the primitive progressions. The general bound is $Kx^\eta(Q+\sqrt{xQ/D})$. At $x=Q=(10^{2j}+1)^2$ and $D=\sqrt x$ the term $Kx^{1/2+\eta}\sqrt{Q/D}$ alone fails for every $\eta<1/4$ and every fixed $K>0$ at arbitrarily large $x$. All applications to Theorem 1 have $QD\le x$.
* [`Transfer`](PalSieve/Transfer.lean) sends an unweighted `ProductLevel b θ` to `SquarefreeLevel b (θ/2)` using `hV`. It uses Möbius inversion, the Euler product and the Basel sum, truncation, the Chinese remainder theorem, and the two dyadic sums in (117)–(118). `one_tenth_direct` uses this transfer with `small_range` and needs no large sieve.
* [`Coefficient energies`](PalSieve/Coefficients.lean), [`Balance`](PalSieve/Balance.lean) and [`Joint`](PalSieve/Joint.lean) give the joint estimate with gain $RC/b^{N/2}+C^{-1/4}$. [`Fibers`](PalSieve/Fibers.lean) and [`Reduction`](PalSieve/Reduction.lean) control the multiplicity in (115) by $DQ\tau(r)/(cr)$ without requiring $(d,q)=1$. For the full product range, [`Overlap`](PalSieve/Overlap.lean) uses doubled digits, [`Col`](PalSieve/Col.lean) handles rational shifts, and [`Product`](PalSieve/Product.lean) combines the two bounds.
* [`Moments`](PalSieve/Moments.lean) proves the separated-sample bound of Appendix A. [`Spacing`](PalSieve/Spacing.lean) applies it on one residue grid and on distinct reduced fractions. [`ThreeRanges`](PalSieve/ThreeRanges.lean) and [`Fifth`](PalSieve/Fifth.lean) give the unconditional product estimate.

### Comparison with Tuxanidy

[`Interfaces`](PalSieve/Interfaces.lean) packages three estimates from [Tuxanidy, arXiv:2603.02549v2](https://arxiv.org/abs/2603.02549v2). Every field of `TuxanidyInputs b` has a proof for every $b\ge2$.

| Field | Reference | Formal version |
| --- | --- | --- |
| `small_range` | Proposition 8.1 (107) | `small_range hb` gives the $1/5$ product level. `product_iff` also allows $x\ge1$, every $\varepsilon>0$ and any fixed multiplier $A>0$ in $DQ\le Ax^{\theta-\varepsilon}$. |
| `medium_fourier` | (114), using Lemma 8.2 and the second estimate of Lemma 8.6 | `medium_fourier hb` accepts any nonnegative upper bound for all shifts $k/m_b$ with $x^{1/2-\varepsilon}\le b^N\le\sqrt x$. `medium_iff` identifies this with the corresponding maximum, zero for an empty window. |
| `lemma_8_6` | First estimate of Lemma 8.6 | `outer_estimate hb` bounds the normalized second moment over all residues, uniformly in the shift, including $L=0$ and $M=0$. For a segment of length $M$ multiply by $b^{2M}$ to undo normalization. |

`inputs_iff` and [`inputs_original`](PalSieve/Ranges.lean) give the conjunctions in both conventions. `tuxanidy_inputs hb` and `inputs_nonempty hb` supply witnesses. `centre_witness` covers the windows at $x=b^{2N}$. [`terminal_shift`](PalSieve/Permutation.lean) proves Lemma 8.7 directly by permuting reduced residues, changing the shift to $b^M\beta$. Neither final square-free bound takes the structure as an extra premise.

## Reproduce the verification

Use Lean 4.24.0 and a built [Mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/tree/v4.24.0) with the package versions in its manifest. The script runs locally with PowerShell and an existing toolchain. It does not install dependencies. The environment variable `LEAN_PATH` should list only the compiled library directories of Mathlib and its dependencies. For example, in a PowerShell session started in the Mathlib checkout, run

```powershell
$packages = @((Get-Location).Path) + @(
    Get-ChildItem -Directory -LiteralPath .lake/packages |
        ForEach-Object { $_.FullName }
)
$env:LEAN_PATH = ($packages | ForEach-Object {
    Join-Path $_ '.lake/build/lib/lean'
} | Where-Object { Test-Path -LiteralPath $_ }) -join [IO.Path]::PathSeparator
```

In the same session, change to this directory and run

```powershell
./verify.ps1 -HashesOnly
./verify.ps1
```

The optional `-Lean` argument selects the executable, `-MathlibPath` overrides `LEAN_PATH` and `-Threads` sets the compiler thread count. Use `-Refresh` only for a deliberate regeneration of the log and manifest after reviewing a change. The verifier pins its expected statement and declaration counts.

The default run checks all listed bytes and the complete inventory. It creates an empty private directory under the sibling `work` directory, compiles the 74 proof modules in order with `--trust=0 -DwarningAsError=true` and runs `Check.lean` with the same flags. Its 198 `#print axioms` reports must each be exactly `[propext, Classical.choice, Quot.sound]` in the specified order. The conditional premise is a parameter of the theorems and appears in their types.

[`Kernel.lean`](Kernel.lean) then imports only the external libraries into a fresh Lean environment at trust level zero and replays the project declarations. It checks 1,364 distinct declarations across 74 modules. Of 1,141 theorem entries, four are repeated entries with identical types, level parameters and proofs. The union of the transitive logical dependencies is checked against the same three foundations. This step relies on the installed Lean kernel and library environment.

The canonical transcript is UTF-8 with LF endings. The default run compares it byte for byte, rechecks the manifest and removes the private build directory. The manifest covers all files in this tree except itself. No compiled project files belong in this directory.
