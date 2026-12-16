module

public import Mathlib

/-!
# Changing prime exponents in a quadratic case of Sun's conjecture

For a positive integer x let F₂(x) be the fractional part of σ₂(x) / x², where σ₂
is the sum of squares of the divisors of x. Orient each change from m to n.
A prime with exponent e has length e + 1, the number of terms of its Euler factor.

We study pairs for which 3 and 5 increase. At 5 the old length is two and
the new length is odd. At every other changing prime the shorter length
divides the longer. Primes with the same exponent in both inputs are unrestricted.

The bounds below are necessary conditions for a collision in this case.
Whether a collision can occur remains open. The general injectivity conjecture
in OEIS A001157 concerns every exponent k ≥ 2 and every pair of positive integers.

This is a port of Ranbaixin's A001157 support bounds, v1.0.0.
-/

namespace A001157

/-- The primes whose exponent increases from m to n, each counted once. -/
@[expose] public def increasing (n m : ℕ) : Finset ℕ :=
  (n.primeFactors ∪ m.primeFactors).filter (fun q ↦ m.factorization q < n.factorization q)

/-- The decreasing primes at least 17 that are absent from n. -/
@[expose] public def vanishing (n m : ℕ) : Finset ℕ :=
  (increasing m n).filter (fun q ↦ 17 ≤ q ∧ n.factorization q = 0)

end A001157

namespace A001157

open ArithmeticFunction

/-- A collision forces at least 13 increases and 9 decreases, hence at least
22 distinct changing primes. At least four primes at or above 17 disappear.
When exactly four do, at least 11 primes decrease and at least 24 change. -/
public theorem changedPrimeBounds {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (old5 : m.factorization 5 = 1) (up5 : m.factorization 5 < n.factorization 5)
    (odd5 : ¬ 2 ∣ n.factorization 5 + 1)
    (up : ∀ q ∈ increasing n m, q ≠ 5 → m.factorization q + 1 ∣ n.factorization q + 1)
    (down : ∀ q ∈ increasing m n, n.factorization q + 1 ∣ m.factorization q + 1)
    (up3 : m.factorization 3 < n.factorization 3)
    (hit : Int.fract (((sigma 2 n : ℕ) : ℚ) / (n : ℚ) ^ 2) =
           Int.fract (((sigma 2 m : ℕ) : ℚ) / (m : ℚ) ^ 2)) :
    13 ≤ (increasing n m).card ∧
    9 ≤ (increasing m n).card ∧
    22 ≤ (increasing n m ∪ increasing m n).card ∧
    4 ≤ (vanishing n m).card ∧
    ((vanishing n m).card = 4 →
      11 ≤ (increasing m n).card ∧ 24 ≤ (increasing n m ∪ increasing m n).card) := by
  sorry

end A001157
