# Changing prime exponents in a quadratic case of Sun's conjecture

Ranbaixin · [Statement](Challenge.lean) · [Lean proof](Solution.lean) · [Sources and automation](formalization.yaml)

## Result

For positive integers put $F(n)=\operatorname{fract}(\sigma_2(n)/n^2)$, with $\sigma_2(n)$
the sum of the squares of the positive divisors. Suppose $F(n)=F(m)$.
Compare the prime exponents in $m$ with those in $n$, in that order. Call the
length of an exponent its successor, including length one for an absent prime.
Assume all of the following.

* The exponent of 5 increases from one to a larger exponent of odd length.
* At every other prime where the exponents differ, the shorter length divides the longer one.
* The exponent of 3 increases.

Then at least **13** primes increase and at least **9** decrease, giving at least
**22 distinct changing primes**. At least four primes at or above 17 disappear
completely. If exactly four disappear in this range, at least **11** primes decrease
and the total is at least **24**. There is no restriction on unchanged factors.
The two sets of changing primes are disjoint.

The Lean statement is `A001157.changedPrimeBounds`. It uses the fractional part of
a rational number and counts primes in the union of the prime divisors of the two inputs.
A missing prime has exponent zero. This proves necessary conditions in the stated
case of [Sun's conjecture](https://oeis.org/A001157). The existence of a collision
and injectivity in general both remain undecided by these bounds.

## Why these counts arise

The normalised divisor sum lies between 1 and 2, with 2 excluded. The fractional
part equality therefore gives equality of the sums. Cancel the unchanged Euler factors.
Write the two products of local increases and reversed decreases as ratios greater
than one. The exceptional change at 5 and the length divisibilities force the common
product to be $27/26$. This fixes several small primes on opposite sides.

The geometric sums obtained by clearing denominators constrain the multiplicative
orders of their bases. The proof counts the required powers of 3 on the increasing
side, then excludes the last small support patterns using the orders and the product
estimate together. On the decreasing side, eight changes with five disappearing large
primes would supply too few factors of 2. With exactly four disappearing large primes
the proof first pins them down to 17, 19, 31 and 43, then forces additional decreases.

This local analysis is useful for searches for collisions, since it rules out
entire support patterns before the sizes of the exponents are specified.
The [original note](https://github.com/Ranbaixin/a001157-support-bounds/blob/4d74dea6843dc085a5fc49a2d4cae6ac276f0d11/README.md)
contains the proof outline, the older 19 and 22 bounds and links to individual lemmas.
The comparable-length criterion is due to ahendricksjm in
[Left to Solve note 720884](https://lefttosolve.com/api/desk/board?problem=OeisA1157.conjecture&since=720883).
The [earlier counts](https://lefttosolve.com/api/desk/board?problem=OeisA1157.conjecture&since=1668899)
were recorded by Ranbaixin. The conjecture is attributed to Zhi-Wei Sun.

## Verification and provenance

Use the toolchain and the Mathlib commit in this repository.
Run `lake build Challenge Solution` and `lake comparator --config comparator.json`.
The Challenge contains the statement hole required for comparison. The proof has
its own copy of the definitions and imports Mathlib independently.

The source repository has a v1.0.0 development using Lean 4.33.1.
This standalone Lean 4.35.0 port selects the required proof declarations,
updates library calls and presents the bounds together in one theorem.
OpenAI Codex assisted with the argument, formalization, port, review and writing.
The internal review is computational and agent-assisted. No external peer review
or priority determination is claimed.
