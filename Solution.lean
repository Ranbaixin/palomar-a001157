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

/-!
## Proof outline

The headings below give module names in Ranbaixin's A001157 support bounds,
commit 4d74dea6843dc085a5fc49a2d4cae6ac276f0d11. The proof keeps the internal
notation of that development. The sets rising n m and reverseFresh n m are
definitionally equal to increasing n m and vanishing n m, respectively.

* The normalized divisor sum has integer part one. A collision gives equality
  of two Euler products after cancelling the unchanged primes. The exception
  at 5 and the short divisor constraints force the common ratio to be 27/26.
* Geometric sums give exact prime valuations. Order counts and product bounds
  constrain both the number of primes on each side and their possible sizes.
  Finite arithmetic certificates use reduction in the Lean kernel.
* In FiveDeepSupport, five_three_thirteen_increasing rules out at most twelve
  increases by counting primes of specified order in the blocks supplying 3.
  The lemma five_three_reverse_nine_eleven combines the valuation at 2 with the case
  of exactly four vanishing primes. The two supports are disjoint.
-/

-- Tail
namespace DivisorPilot

private theorem step (x r : ℕ) (hx : 0 < x) :
    (r : ℚ) / ((x : ℚ) + 1) ^ (r + 1) ≤
      1 / (x : ℚ) ^ r - 1 / ((x : ℚ) + 1) ^ r := by
  have h : 0 < (x : ℚ) := by exact_mod_cast hx
  have hp : 0 < (x : ℚ) + 1 := by positivity
  have h₁ := one_add_mul_le_pow (a := (1 : ℚ) / x)
      (by linarith [show (0 : ℚ) < 1 / x by positivity] : -2 ≤ (1 : ℚ) / x) r
  have h₂ : (1 : ℚ) + (r : ℚ) / ((x : ℚ) + 1) ≤ (((x : ℚ) + 1) / x) ^ r := by
    calc
      _ ≤ 1 + (r : ℚ) / x := by gcongr; linarith
      _ = 1 + (r : ℚ) * (1 / x) := by ring
      _ ≤ _ := h₁.trans_eq (by congr 1; field_simp)
  rw [div_pow] at h₂
  rw [pow_succ]
  field_simp [ne_of_gt h, ne_of_gt hp] at h₂ ⊢
  nlinarith

/-- The finite tail after d is strictly smaller than its leading term
whenever the exponent is at least d+1. -/
theorem tail_lt (d r count : ℕ) (hd : 0 < d) (hdr : d ≤ r) :
    (∑ i ∈ Finset.range count, (1 : ℚ) / ((d : ℚ) + i + 1) ^ (r+1)) <
      1 / (d : ℚ) ^ (r+1) := by
  have hr : 0 < (r : ℚ) := by exact_mod_cast (lt_of_lt_of_le hd hdr)
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have bound (t : ℕ) :
      (r : ℚ) * (∑ i ∈ Finset.range t, (1 : ℚ) / ((d : ℚ) + i + 1) ^ (r+1)) ≤
        1 / (d : ℚ) ^ r - 1 / ((d : ℚ) + t) ^ r := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hs := step (d + t) r (by omega)
      push_cast at hs ⊢
      rw [Finset.sum_range_succ, mul_add]
      simp only [← add_assoc, mul_one_div] at *
      linarith
  have hb := bound count
  have tailpos : 0 < (1 : ℚ) / ((d : ℚ) + count) ^ r := by positivity
  have S : 0 ≤ ∑ i ∈ Finset.range count, (1 : ℚ) / ((d : ℚ) + i + 1) ^ (r+1) := by positivity
  rw [pow_succ, ← div_div, lt_div_iff₀ hdq]
  have hdrq : (d : ℚ) ≤ r := by exact_mod_cast hdr
  nlinarith [mul_nonneg (sub_nonneg.mpr hdrq) S]

private def w (k n : ℕ) : ℚ := 1 / (n : ℚ)^k

private theorem subset_tail (s : Finset ℕ) (d r N : ℕ)
    (hd : 0 < d) (hdr : d ≤ r) (hs : s ⊆ Finset.Ico (d+1) N) :
    (∑ i ∈ s, w (r+1) i) < w (r+1) d := by
  calc
    _ ≤ ∑ i ∈ Finset.Ico (d+1) N, w (r+1) i :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by unfold w; positivity)
    _ = ∑ j ∈ Finset.range (N-(d+1)), (1 : ℚ) / ((d : ℚ) + j + 1) ^ (r+1) := by
      rw [Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp only [w, Nat.cast_add, Nat.cast_one]
      ring_nf
    _ < _ := tail_lt d r _ hd hdr

end DivisorPilot

namespace DivisorPilot
open ArithmeticFunction

private theorem normalized (n k : ℕ) (hn : 0 < n) :
    ((sigma k n : ℕ) : ℚ) / (n : ℚ)^k = ∑ j ∈ n.divisors, w k j := by
  rw [sigma_apply, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, ← Nat.sum_div_divisors n (w k)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.pos_of_mem_divisors hi
  have hdiv := (Nat.mem_divisors.mp hi).1
  have hx : ((n / i : ℕ) : ℚ) * (i : ℚ) = n := by exact_mod_cast Nat.div_mul_cancel hdiv
  have hpos : 0 < ((n / i : ℕ) : ℚ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hn hdiv) hi'
  rw [← div_eq_mul_inv]
  simp only [w, Nat.cast_pow]
  rw [← hx, mul_pow]
  field_simp

private theorem floor_one (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    ⌊∑ j ∈ n.divisors, w (r+1) j⌋ = 1 := by
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
  have hex := Finset.sum_erase_add n.divisors (w (r+1)) h1
  have sub : n.divisors.erase 1 ⊆ Finset.Ico (1+1) (n+1) := by
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    have := Nat.pos_of_mem_divisors hj
    have := Nat.le_of_dvd hn (Nat.mem_divisors.mp hj).1
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hu := subset_tail _ 1 r _ (by decide) hr sub
  have hl : 0 ≤ ∑ j ∈ n.divisors.erase 1, w (r+1) j :=
    Finset.sum_nonneg (fun _ _ => by unfold w; positivity)
  have hw : w (r+1) 1 = 1 := by simp [w]
  rw [hw] at hu hex
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- A bridge for further collision tests: the integer part is always one. -/
theorem fract_sigma_eq_sub_one (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) :
    Int.fract (((sigma k n : ℕ) : ℚ) / (n : ℚ)^k) = ((sigma k n : ℕ) : ℚ) / (n : ℚ)^k - 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [normalized n _ hn, Int.fract, floor_one n r hn (by omega), Int.cast_one]

/-- The fractional part is the reciprocal-power sum over all divisors except one. -/
theorem fract_eq_divisor_tail (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) :
    Int.fract (((sigma k n : ℕ) : ℚ) / (n : ℚ)^k) = ∑ d ∈ n.divisors.erase 1, 1/(d:ℚ)^k := by
  rw [fract_sigma_eq_sub_one _ _ hn hk, normalized _ _ hn]
  have h := Finset.sum_erase_add n.divisors (w k) (Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩)
  simpa [w] using (eq_sub_of_add_eq h).symm

end DivisorPilot

-- Valuation
namespace DivisorPilot.TwoAdic
open ArithmeticFunction

/-- The exact fractional part appearing in Sun's conjecture. -/
def F (k n : ℕ) : ℚ := Int.fract (((sigma k n : ℕ) : ℚ) / (n : ℚ)^k)

end DivisorPilot.TwoAdic

-- Separation
namespace DivisorPilot.Separation
open Finset ArithmeticFunction TwoAdic

private theorem square_bound (n p k : ℕ) (hn : 0 < n) (hk : 2 ≤ k)
    (hmin : ∀ d ∈ n.divisors.erase 1, p ≤ d) :
    (p:ℚ)^k * F k n ≤ ∑ d ∈ n.divisors.erase 1, ((p:ℚ)/d)^2 := by
  rw [F, fract_eq_divisor_tail _ _ hn hk, mul_sum]
  apply sum_le_sum
  intro d hd
  have hd₀ := Nat.pos_of_mem_divisors (mem_erase.mp hd).2
  have hpos : 0 < (d:ℚ) := by exact_mod_cast hd₀
  have hle : (p:ℚ)/d ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hmin d hd)
  calc
    _ = ((p:ℚ)/d)^k := by rw [div_pow]; ring
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) hle hk

private theorem odd_series (N : ℕ) :
    (∑ i ∈ range N, ((2:ℚ)/(2*i+3))^2) ≤ 1 - 1/((N:ℚ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hn : 0 ≤ (n:ℚ) := by positivity
    have step : ((2:ℚ)/(2*n+3))^2 ≤ 1/((n:ℚ)+1)-1/((n:ℚ)+1+1) := by
      field_simp
      nlinarith
    linarith

private theorem progression_sum (p b c N : ℕ) (hb : 0 < b) :
    (∑ d ∈ (range N).image (fun i => b*i+c), ((p:ℚ)/d)^2) =
        ∑ i ∈ range N, ((p:ℚ)/((b:ℚ)*i+c))^2 := by
  rw [sum_image (by
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel h) : Set.InjOn _ _)]
  simp

/-- All odd inputs lie strictly below the contribution of the divisor 2. -/
theorem odd_below_two (n k : ℕ) (hn : Odd n) (hk : 2 ≤ k) :
    F k n < 1/(2:ℚ)^k := by
  let s := (range n).image (fun i => 2*i+3)
  have prop (d : ℕ) (hd : d ∈ n.divisors.erase 1) : 1 < d ∧ ¬2 ∣ d := by
    obtain ⟨h1,hm⟩ := mem_erase.mp hd
    have := Nat.pos_of_mem_divisors hm
    have hdn := (Nat.mem_divisors.mp hm).1
    obtain ⟨z,hz⟩ := hn
    exact ⟨by omega, fun he => by have := he.trans hdn; omega⟩
  have sub : n.divisors.erase 1 ⊆ s := by
    intro d hd
    obtain ⟨h1,he⟩ := prop d hd
    have hb := Nat.le_of_dvd hn.pos (Nat.mem_divisors.mp (mem_erase.mp hd).2).1
    exact mem_image.mpr ⟨(d-3)/2,mem_range.mpr (by omega),by omega⟩
  have h := square_bound n 2 k hn.pos hk (fun d hd => (prop d hd).1)
  have z := sum_le_sum_of_subset_of_nonneg sub
      (fun d _ _ => by positivity : ∀ d ∈ s, d ∉ n.divisors.erase 1 → 0 ≤ ((2:ℚ)/d)^2)
  dsimp only [s] at z
  have series := progression_sum 2 2 3 n (by decide)
  norm_num only [Nat.cast_ofNat] at series
  rw [series] at z
  have cmp := (h.trans z).trans (odd_series n)
  apply (lt_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  linarith [show 0 < 1/((n:ℚ)+1) by positivity]

abbrev R (k n : ℕ) : ℚ := (sigma k n : ℚ)/(n:ℚ)^k

theorem F_eq (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) : F k n = R k n - 1 :=
  fract_sigma_eq_sub_one n k hn hk

theorem R_mul {m n k : ℕ} (hmn : m.Coprime n) : R k (m*n) = R k m * R k n := by
  simp only [R, isMultiplicative_sigma.map_mul_of_coprime hmn, Nat.cast_mul, mul_pow]
  ring

theorem divisor_lower (n p k : ℕ) (hp : 1 < p) (hn : 0 < n) (hpn : p ∣ n) (hk : 2 ≤ k) :
    1/(p:ℚ)^k ≤ F k n := by
  rw [F, fract_eq_divisor_tail _ _ hn hk]
  exact single_le_sum (f := fun d : ℕ => 1/(d:ℚ)^k) (fun _ _ => by positivity)
    (mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hpn,hn.ne'⟩⟩)

/-- For every exponent, all odd inputs precede all even inputs. -/
theorem odd_lt_even (m n k : ℕ) (hm : Odd m) (hn : 0 < n) (he : 2 ∣ n) (hk : 2 ≤ k) :
    F k m < F k n :=
  (odd_below_two m k hm hk).trans_le (divisor_lower n 2 k (by decide) hn he hk)

def geom (q t : ℕ) : ℕ := ∑ i ∈ range t, q^i

theorem geom_add (q i j : ℕ) : geom q (i+j) = geom q i + q^i*geom q j := by
  simp [geom, sum_range_add, pow_add, mul_sum]

/-- Split a geometric sum into consecutive blocks of length d. -/
theorem geom_chunks (x d t : ℕ) : geom x (d*t) = geom x d * geom (x^d) t := by
  induction t with
  | zero => simp [geom]
  | succ t ih =>
    rw [Nat.mul_succ,geom_add,ih,pow_mul]
    change _ = geom x d * ∑ i ∈ range (t+1), (x^d)^i
    rw [sum_range_succ]
    unfold geom
    ring

end DivisorPilot.Separation

-- EulerRatio
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

/-- The normalized Euler factor, with base `q = p^k` and exponent `e`. -/
def factor (q e : ℕ) : ℚ := (geom q (e+1) : ℚ) / (q:ℚ)^e

def jump (q a b : ℕ) : ℚ := factor q b / factor q a

/-- The part of the denominator left by the lower geometric sum. -/
def obstruction (q a b : ℕ) : ℕ := geom q (a+1) / geom q ((a+1).gcd (b+1))

theorem geom_succ_pos (q e : ℕ) : 0 < geom q (e+1) := by
  rw [geom, sum_range_succ']
  simp

theorem factor_pos {q : ℕ} (hq : 0 < q) (e : ℕ) : 0 < factor q e := by
  unfold factor
  have := geom_succ_pos q e
  positivity

@[simp] theorem factor_zero (q : ℕ) : factor q 0 = 1 := by simp [factor, geom]

theorem geom_gcd {q : ℕ} (hq : 1 < q) (u v : ℕ) :
    (geom q u).gcd (geom q v) = geom q (u.gcd v) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq)
  rw [← Nat.gcd_mul_right, show geom q u * (q-1) = q^u-1 from geom_sum_mul_of_one_le hq.le u,
    show geom q v * (q-1) = q^v-1 from geom_sum_mul_of_one_le hq.le v,
    Nat.pow_sub_one_gcd_pow_sub_one]
  exact (geom_sum_mul_of_one_le hq.le _).symm

theorem obstruction_of_lengths {q a b : ℕ} (h : a+1 ∣ b+1) : obstruction q a b = 1 := by
  rw [obstruction, Nat.gcd_eq_left h, Nat.div_self (geom_succ_pos q a)]

/-- The local fraction is in lowest terms after removing the geometric gcd. -/
theorem jump_den {q a b : ℕ} (hq : 1 < q) (hab : a ≤ b) :
    (jump q a b).den = q^(b-a) * obstruction q a b := by
  let g := (geom q (a+1)).gcd (geom q (b+1))
  let u := geom q (b+1)/g
  let t := geom q (a+1)/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (geom_succ_pos q a)
  have hu : u*g = geom q (b+1) := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ht : t*g = geom q (a+1) := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have htpos : 0 < t := by
    have := geom_succ_pos q a
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at ht
    omega
  have hb : q^b = q^a*q^(b-a) := by rw [←pow_add, Nat.add_sub_of_le hab]
  have obs : obstruction q a b = t := by simp only [obstruction, t, g, geom_gcd hq]
  rw [obs]
  suffices h : jump q a b = (u:ℚ)/(q^(b-a)*t : ℕ) by
    rw [h]
    have copG : (geom q (b+1)).Coprime q := by
      rw [geom,sum_range_succ']
      simp only [pow_zero,pow_succ,←sum_mul]
      rw [add_comm,Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left _
    have copQ := Nat.Coprime.coprime_dvd_left (show u ∣ geom q (b+1) from ⟨g,hu.symm⟩) copG
    have cop : u.Coprime (q^(b-a)*t) :=
        (copQ.pow_right _).mul_right (Nat.coprime_div_gcd_div_gcd hg).symm
    have pos : 0 < q^(b-a)*t := Nat.mul_pos (pow_pos (zero_lt_one.trans hq) _) htpos
    have e := Rat.den_div_eq_of_coprime (a:=(u:ℤ)) (b:=((q^(b-a)*t:ℕ):ℤ))
        (by exact_mod_cast pos) (by simpa only [Int.natAbs_natCast] using cop)
    exact_mod_cast (by simpa only [Int.cast_natCast] using
        e : (((u:ℚ)/(q^(b-a)*t : ℕ)).den:ℤ) = (q^(b-a)*t:ℕ))
  unfold jump factor
  rw [←hu, ←ht, ← Nat.cast_pow, hb]
  push_cast
  have hqp : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by omega)
  have hgp : 0 < (g:ℚ) := by exact_mod_cast hg
  have htp : 0 < (t:ℚ) := by exact_mod_cast htpos
  field_simp

private theorem geom_cast {q : ℕ} (hq : 1 < q) (e : ℕ) :
    (geom q (e+1):ℚ) * ((q:ℚ)-1) = (q:ℚ)^(e+1)-1 := by
  have h : geom q (e+1)*(q-1) = q^(e+1)-1 := geom_sum_mul_of_one_le hq.le _
  have hpow : 1 ≤ q^(e+1) := Nat.one_le_pow _ _ (by omega)
  have hc := congrArg (fun z : ℕ => (z:ℚ)) h
  simpa only [Nat.cast_mul, Nat.cast_sub hq.le,
      Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] using hc

theorem jump_formula {q a b : ℕ} (hq : 1 < q) (hab : a ≤ b) :
    jump q a b = 1 + (1 - 1/(q:ℚ)^(b-a))/((q:ℚ)^(a+1)-1) := by
  let Q : ℚ := q
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq
  have ha := geom_cast hq a
  have hb := geom_cast hq b
  change _*(Q-1) = Q^(a+1)-1 at ha
  change _*(Q-1) = Q^(b+1)-1 at hb
  have pa : 1 < Q^(a+1) := one_lt_pow₀ hQ (by omega)
  have pq : 0 < Q := by linarith
  have split : Q^b = Q^a*Q^(b-a) := by rw [←pow_add,Nat.add_sub_of_le hab]
  have hb' : Q^(b+1) = Q^(a+1)*Q^(b-a) := by rw [pow_succ,split,pow_succ]; ring
  rw [hb'] at hb
  change ((geom q (b+1):ℚ)/Q^b) / ((geom q (a+1):ℚ)/Q^a) = _
  change _ = 1 + (1 - 1/Q^(b-a))/(Q^(a+1)-1)
  rw [eq_div_iff (ne_of_gt (sub_pos.mpr hQ)) |>.mpr ha,
    eq_div_iff (ne_of_gt (sub_pos.mpr hQ)) |>.mpr hb, split]
  field_simp [ne_of_gt (sub_pos.mpr hQ), ne_of_gt (sub_pos.mpr pa)]
  ring

theorem jump_one_lt {q a b : ℕ} (hq : 1 < q) (hab : a < b) : 1 < jump q a b := by
  rw [jump_formula hq hab.le]
  have hQ : 1 < (q:ℚ) := by exact_mod_cast hq
  have hl := one_lt_pow₀ hQ (show b-a ≠ 0 by omega)
  have hd := one_lt_pow₀ hQ (show a+1 ≠ 0 by omega)
  have h := one_div_lt_one_div_of_lt (by norm_num : (0:ℚ) < 1) hl
  simp only [div_one] at h
  linarith [div_pos (sub_pos.mpr h) (sub_pos.mpr hd)]

theorem jump_lt {q a b : ℕ} (hq : 1 < q) (hab : a ≤ b) :
    jump q a b < 1 + 1/((q:ℚ)^(a+1)-1) := by
  rw [jump_formula hq hab]
  have hQ : 1 < (q:ℚ) := by exact_mod_cast hq
  have hd := one_lt_pow₀ hQ (show a+1 ≠ 0 by omega)
  have hpos := pow_pos (zero_lt_one.trans hQ) (b-a)
  gcongr
  linarith [one_div_pos.mpr hpos]

/-- Primes at which the first exponent strictly exceeds the second. -/
def rising (n m : ℕ) : Finset ℕ :=
  (n.primeFactors ∪ m.primeFactors).filter (fun p ↦ m.factorization p < n.factorization p)

theorem mem_rising {n m p : ℕ} : p ∈ rising n m ↔ m.factorization p < n.factorization p := by
  simp only [rising, mem_filter, and_iff_right_iff_imp]
  intro h
  apply mem_union_left
  rw [←Nat.support_factorization, Finsupp.mem_support_iff]
  omega

theorem rising_prime {n m p : ℕ} (h : p ∈ rising n m) : p.Prime :=
  (mem_union.mp (mem_filter.mp h).1).elim
      Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors

def side (k n m : ℕ) : ℚ := ∏ p ∈ rising n m, jump (p^k) (m.factorization p) (n.factorization p)

def powers (k n m : ℕ) : ℕ := ∏ p ∈ rising n m, (p^k)^(n.factorization p-m.factorization p)

def obstructions (k n m : ℕ) : ℕ :=
  ∏ p ∈ rising n m, obstruction (p^k) (m.factorization p) (n.factorization p)

theorem factor_prime (k p e : ℕ) (hp : p.Prime) : R k (p^e) = factor (p^k) e := by
  simp only [R, factor, sigma_apply_prime_pow hp, geom, ←pow_mul, Nat.cast_pow]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.mul_comm]
  · rw [Nat.mul_comm]

private theorem product_on_support {n k : ℕ} {s : Finset ℕ} (hn : 0 < n) (h : n.primeFactors ⊆ s) :
    R k n = ∏ p ∈ s, factor (p^k) (n.factorization p) := by
  rw [Nat.multiplicative_factorization (R k) (fun _ _ => R_mul) (by simp [R]) hn.ne']
  change (∏ p ∈ n.factorization.support, R k (p^n.factorization p)) = _
  rw [Nat.support_factorization]
  calc
    _ = ∏ p ∈ n.primeFactors, factor (p^k) (n.factorization p) :=
      prod_congr rfl (fun p hp => factor_prime _ _ _ (Nat.prime_of_mem_primeFactors hp))
    _ = _ := prod_subset h (fun p _ hnot => by
      have z : n.factorization p = 0 := by simpa [←Nat.support_factorization] using hnot
      simp [z])

theorem collision_iff_sides {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k) :
    F k n = F k m ↔ side k n m = side k m n := by
  let s := n.primeFactors ∪ m.primeFactors
  let localFactor := fun d p : ℕ => factor (p^k) (d.factorization p)
  have pos (d p : ℕ) (hp : p ∈ s) : 0 < localFactor d p := by
    have prime := (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    exact factor_pos (pow_pos prime.pos _) _
  have rn := product_on_support (k:=k) hn (s:=s) subset_union_left
  have rm := product_on_support (k:=k) hm (s:=s) subset_union_right
  change R k n = ∏ p ∈ s, localFactor n p at rn
  change R k m = ∏ p ∈ s, localFactor m p at rm
  have cross : R k n * side k m n = R k m * side k n m := by
    rw [rn, rm]
    simp only [side, rising, union_comm m.primeFactors n.primeFactors, prod_filter]
    rw [←prod_mul_distrib, ←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hpn := (pos n p hp).ne'
    have hpm := (pos m p hp).ne'
    rcases lt_trichotomy (n.factorization p) (m.factorization p) with h | h | h
    · simp only [h, ite_true, ite_eq_right (not_lt.mpr h.le), mul_one, jump, localFactor] at *
      field_simp
    · simp [h, localFactor]
    · simp only [h, ite_true, ite_eq_right (not_lt.mpr h.le), mul_one, jump, localFactor] at *
      field_simp
  have rpos : 0 < R k m := rm ▸ prod_pos (fun p hp => pos _ p hp)
  have spos : 0 < side k m n := prod_pos fun p hp =>
    div_pos (factor_pos (pow_pos (rising_prime hp).pos _) _)
        (factor_pos (pow_pos (rising_prime hp).pos _) _)
  rw [F_eq n k hn hk,F_eq m k hm hk, sub_left_inj]
  constructor
  · intro h
    rw [h] at cross
    exact (mul_left_cancel₀ rpos.ne' cross).symm
  · intro h
    rw [h] at cross
    exact mul_right_cancel₀ spos.ne' cross

theorem side_den_dvd (k n m : ℕ) (hk : 0 < k) :
    (side k n m).den ∣ powers k n m * obstructions k n m := by
  let f := fun p => jump (p^k) (m.factorization p) (n.factorization p)
  have prodDen (s : Finset ℕ) : (∏ p ∈ s, f p).den ∣ ∏ p ∈ s, (f p).den := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      simp only [prod_insert hp]
      exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul_left _ ih)
  refine (prodDen _).trans ?_
  rw [powers, obstructions, ←prod_mul_distrib]
  exact prod_dvd_prod_of_dvd _ _ (fun p hp =>
    dvd_of_eq (jump_den (one_lt_pow₀ (rising_prime hp).one_lt hk.ne') (mem_rising.mp hp).le))

theorem powers_coprime (k n m : ℕ) : (powers k n m).Coprime (powers k m n) := by
  unfold powers
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  have ne : p ≠ q := by
    rintro rfl
    have := mem_rising.mp hp
    have := mem_rising.mp hq
    omega
  exact ((((rising_prime hp).coprime_iff_not_dvd.mpr
    (fun h => ne (((Nat.dvd_prime (rising_prime hq)).mp h).resolve_left
        (rising_prime hp).ne_one))).pow_left _).pow_right _).pow_left _ |>.pow_right _

/-- The common reduced denominator divides the product of geometric obstructions
from the two sides; powers of distinct base primes cancel out of this bound. -/
theorem collision_den_dvd {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k)
    (hit : F k n = F k m) :
    (side k n m).den ∣ obstructions k n m * obstructions k m n := by
  have h := (collision_iff_sides hn hm hk).mp hit
  let d := (side k n m).den
  let b := obstructions k n m * obstructions k m n
  have h1 : d ∣ powers k n m * b := by
    simpa only [b, ←mul_assoc] using dvd_mul_of_dvd_left
        (side_den_dvd k n m (by omega)) (obstructions k m n)
  have h2 : d ∣ powers k m n * b := by
    have h' := dvd_mul_of_dvd_left (side_den_dvd k m n (by omega)) (obstructions k n m)
    rw [←h] at h'
    simpa only [b, mul_left_comm, mul_comm, mul_assoc] using h'
  have both := Nat.dvd_gcd h1 h2
  rwa [Nat.gcd_mul_right, (powers_coprime k n m).gcd_eq_one, one_mul] at both

end DivisorPilot.EulerRatio

-- EulerRatioBounds
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

theorem side_one_lt {n m k : ℕ} (hk : 0 < k) (h : (rising n m).Nonempty) : 1 < side k n m := by
  have := prod_lt_prod_of_nonempty₀ (f:=fun _ : ℕ => (1:ℚ)) (g:=fun p =>
    jump (p^k) (m.factorization p) (n.factorization p)) (fun _ _ => zero_lt_one)
    (fun p hp => jump_one_lt (one_lt_pow₀ (rising_prime hp).one_lt hk.ne') (mem_rising.mp hp)) h
  simpa only [prod_const_one, side] using this

end DivisorPilot.EulerRatio

-- EulerRatioFamilies
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

/-- Every shorter length divides the longer length on this side. -/
def aligned (n m : ℕ) : Prop :=
  ∀ r ∈ rising n m, m.factorization r+1 ∣ n.factorization r+1

def alignedExcept (p n m : ℕ) : Prop :=
  ∀ r ∈ rising n m, r ≠ p → m.factorization r+1 ∣ n.factorization r+1

theorem obstructions_aligned {n m : ℕ} (k : ℕ) (h : aligned n m) : obstructions k n m = 1 :=
  prod_eq_one fun _ hr => obstruction_of_lengths (h _ hr)

theorem obstructions_single {p n m : ℕ} (k : ℕ) (hp : p ∈ rising n m) (h : alignedExcept p n m) :
    obstructions k n m = obstruction (p^k) (m.factorization p) (n.factorization p) :=
  prod_eq_single_of_mem p hp (fun r hr ne => obstruction_of_lengths (h r hr ne))

theorem opposite_nonempty {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k)
    (hit : F k n = F k m) (h : (rising n m).Nonempty) : (rising m n).Nonempty := by
  by_contra! hempty
  have e := (collision_iff_sides hn hm hk).mp hit
  have g := side_one_lt (by omega : 0 < k) h
  rw [e] at g
  simp [side, hempty] at g

/-- At a single exception the reduced denominator divides the gcd with the pure
prime powers on the opposite side. This includes pairs of different supports. -/
theorem single_exception_den {p n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k)
    (hit : F k n = F k m) (hp : p ∈ rising n m) (hl : alignedExcept p n m) (hr : aligned m n) :
    (side k m n).den ∣ (obstruction (p^k) (m.factorization p) (n.factorization p)).gcd
      (powers k m n) := by
  have d := collision_den_dvd hn hm hk hit
  rw [obstructions_single k hp hl, obstructions_aligned k hr, mul_one,
    (collision_iff_sides hn hm hk).mp hit] at d
  have e := side_den_dvd k m n (by omega)
  rw [obstructions_aligned k hr,mul_one] at e
  exact Nat.dvd_gcd d e

end DivisorPilot.EulerRatio

-- SinglePrimeDen
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

/-- The orientation places the single nondividing length on the increasing side. -/
structure OneException (p n m : ℕ) : Prop where
  large : 5 ≤ p
  rises : p ∈ rising n m
  lower : m.factorization p = 1
  exceptional : ¬ 2 ∣ n.factorization p + 1
  other : alignedExcept p n m
  reverse : aligned m n

def alignedBlock (k n m q : ℕ) : ℕ :=
  geom ((q^k)^(m.factorization q+1)) ((n.factorization q+1)/(m.factorization q+1))

def otherBlocks (k p n m : ℕ) : ℕ :=
  ∏ q ∈ (rising n m).erase p, alignedBlock k n m q

theorem block_eq {k n m q h : ℕ}
    (len : n.factorization q+1 = (m.factorization q+1)*h) :
    alignedBlock k n m q = geom ((q^k)^(m.factorization q+1)) h := by
  simp [alignedBlock,len, Nat.mul_div_cancel_left _ (by omega : 0 < m.factorization q+1)]

private theorem clear_jump {Q a b : ℕ} (pos : 0 < Q) (le : a ≤ b) :
    jump Q a b * (Q^(b-a):ℕ) = (geom Q (b+1):ℚ)/geom Q (a+1) := by
  have pq : 0 < (Q:ℚ) := by exact_mod_cast pos
  have pg : 0 < (geom Q (a+1):ℚ) := by exact_mod_cast geom_succ_pos Q a
  unfold jump factor
  rw [Nat.cast_pow,show (Q:ℚ)^b = (Q:ℚ)^a*(Q:ℚ)^(b-a) by rw [←pow_add,Nat.add_sub_of_le le]]
  field_simp

theorem cleared_positive {k n m p : ℕ} (H : OneException p n m) :
    side k n m * (powers k n m:ℚ) =
        ((geom (p^k) (n.factorization p+1)*otherBlocks k p n m:ℕ):ℚ)/(p^k+1:ℕ) := by
  unfold side powers
  rw [Nat.cast_prod,←prod_mul_distrib,←mul_prod_erase _ _ H.rises]
  rw [clear_jump (pow_pos (rising_prime H.rises).pos _) (mem_rising.mp H.rises).le,H.lower]
  have two : geom (p^k) (1+1) = p^k+1 := by simp [geom,sum_range_succ,Nat.add_comm]
  rw [two,Nat.cast_mul,div_mul_eq_mul_div]
  congr 2
  rw [otherBlocks,Nat.cast_prod]
  apply prod_congr rfl
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  obtain ⟨h,len⟩ := H.other q mem ne
  have glu := geom_succ_pos (q^k) (m.factorization q)
  rw [clear_jump (pow_pos (rising_prime mem).pos _)
      (mem_rising.mp mem).le,block_eq len,len,geom_chunks,Nat.cast_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast glu.ne')

theorem exception_geom_coprime {p n m k : ℕ} (H : OneException p n m) :
    (geom (p^k) (n.factorization p+1)).Coprime (p^k+1) := by
  have hg := geom_gcd (q:=p^k)
  have pos := (rising_prime H.rises).pos
  by_cases hk : k = 0
  · simp only [hk,pow_zero,geom,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr H.exceptional).symm
  have g : (n.factorization p+1).gcd 2 = 1 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr H.exceptional).symm
  rw [Nat.Coprime,←show geom (p^k) 2 = p^k+1 by simp [geom,sum_range_succ,Nat.add_comm],
    hg (one_lt_pow₀ (rising_prime H.rises).one_lt hk),g]
  simp [geom]

private theorem den_nat_fraction (a b : ℕ) (hb : 0 < b) :
    ((a:ℚ)/b).den = b / a.gcd b := by
  have e := Rat.den_divInt (a:ℤ) (b:ℤ)
  rwa [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, ite_eq_right
      (by exact_mod_cast hb.ne'),
    Int.natAbs_natCast, Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast,Nat.gcd_comm b a] at e

private theorem den_mul_coprime (x : ℚ) (A : ℕ) (cop : A.Coprime x.den) :
    (x*(A:ℚ)).den = x.den := by
  rw [Rat.mul_den]
  simp only [Rat.den_natCast,Rat.num_natCast,Int.natAbs_mul,Int.natAbs_natCast,mul_one]
  rw [cop.gcd_mul_right_cancel,x.reduced.gcd_eq_one,Nat.div_one]

/-- Under a collision, the positive aligned blocks determine the entire
reduced denominator, including the multiplicity of each prime. -/
theorem common_den_exact {p n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k)
    (H : OneException p n m) (hit : F k n = F k m) :
    (side k m n).den = (p^k+1) / ((otherBlocks k p n m).gcd (p^k+1)) := by
  have eqn := (collision_iff_sides hn hm hk).mp hit
  have d := (Nat.dvd_gcd_iff.mp (single_exception_den hn hm hk hit H.rises H.other H.reverse)).2
  have cop := Nat.Coprime.coprime_dvd_right d (powers_coprime k n m)
  have e := cleared_positive (k:=k) H
  rw [eqn] at e
  rw [←den_mul_coprime _ _ cop, e, den_nat_fraction _ _ (by omega),
    (exception_geom_coprime H).gcd_mul_left_cancel]

/-- With a common denominator dividing the obstruction, all increasing base
powers must divide the positive geometric numerator. -/
theorem positive_powers_dvd {p n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k)
    (H : OneException p n m) (hit : F k n = F k m) :
    powers k n m ∣ geom (p^k) (n.factorization p+1)*otherBlocks k p n m := by
  have posB : 0 < p^k+1 := by omega
  have eqn := (collision_iff_sides hn hm hk).mp hit
  have d : (side k n m).den ∣ p^k+1 := by
    rw [eqn,common_den_exact hn hm hk H hit]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  let x := side k n m
  have int : ∃ z : ℤ, x*(p^k+1:ℕ) = (z:ℚ) := by
    obtain ⟨j,hj⟩ := (show x.den ∣ p^k+1 from d)
    refine ⟨x.num*j,?_⟩
    have hnum := (div_eq_iff (by exact_mod_cast x.den_nz : (x.den:ℚ) ≠ 0)).mp x.num_div_den
    rw [hj,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,hnum]
    ring
  have e := (eq_div_iff (by exact_mod_cast posB.ne' : ((p^k+1:ℕ):ℚ) ≠ 0)).mp
      (cleared_positive (k:=k) H)
  obtain ⟨z,hz⟩ := int
  change side k n m * _ = _ at hz
  have clear : (geom (p^k) (n.factorization p+1)*otherBlocks k p n m:ℚ) = (powers k n m:ℚ)*z := by
    rw [Nat.cast_mul] at e
    calc
      _ = (side k n m * (powers k n m:ℚ)) * ((p^k+1:ℕ):ℚ) := e.symm
      _ = (powers k n m:ℚ) * (side k n m * ((p^k+1:ℕ):ℚ)) := by ring
      _ = _ := by rw [hz]
  exact Int.natCast_dvd_natCast.mp ⟨z,by exact_mod_cast clear⟩

theorem geom_coprime_base (r e : ℕ) : (geom r (e+1)).Coprime r := by
  rw [geom,sum_range_succ']
  simp only [pow_zero,pow_succ,←sum_mul]
  rw [add_comm,Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left _

theorem length_pos {n m q h : ℕ} (len : n.factorization q+1 = (m.factorization q+1)*h) :
    0 < h := by by_contra! zero; have := Nat.eq_zero_of_le_zero zero; simp_all

theorem block_coprime {q k n m h : ℕ} (len : n.factorization q+1 = (m.factorization q+1)*h) :
    (q^k).Coprime (alignedBlock k n m q) := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (length_pos len).ne'
  rw [block_eq len,hi]
  exact Nat.Coprime.coprime_dvd_left (dvd_pow_self _ (by omega)) (geom_coprime_base _ i).symm

end DivisorPilot.EulerRatio

-- Rigidity
namespace DivisorPilot.Rigidity
open Finset ArithmeticFunction TwoAdic

private theorem midpoint_step (x : ℚ) (hx : 1 ≤ x) (r : ℕ) :
    (r:ℚ)/x^(r+1) ≤ 1/(x-1/2)^r - 1/(x+1/2)^r := by
  let L := x/(x-1/2)
  let H := x/(x+1/2)
  have hminus : 0 < x-1/2 := by linarith
  have hplus : 0 < x+1/2 := by linarith
  have hx₀ : 0 < x := by linarith
  have eL : L*(x-1/2) = x := div_mul_cancel₀ _ hminus.ne'
  have eH : H*(x+1/2) = x := div_mul_cancel₀ _ hplus.ne'
  have hL : x*(L-1) = L/2 := by linarith only [eL]
  have hH : x*(1-H) = H/2 := by linarith only [eH]
  have havg : 2 ≤ L+H := by
    have iden : (L+H-2)*((x-1/2)*(x+1/2)) = 1/2 := by
      linear_combination (x+1/2)*eL + (x-1/2)*eH
    by_contra! bad
    linarith only [iden, mul_neg_of_neg_of_pos (sub_neg.mpr bad) (mul_pos hminus hplus)]
  have bern (z : ℚ) (hz : 0 ≤ z) (t : ℕ) : 1+(t:ℚ)*(z-1) ≤ z^t := by
    simpa using one_add_mul_le_pow (a := z-1) (by linarith) t
  have means (t : ℕ) : 2 ≤ L^t + H^t := by
    have hl := bern L (by dsimp [L]; positivity) t
    have hh := bern H (by dsimp [H]; positivity) t
    nlinarith only [hl,hh,mul_nonneg (Nat.cast_nonneg (α := ℚ) t) (sub_nonneg.mpr havg)]
  have bound (t : ℕ) : (t:ℚ) ≤ x*(L^t-H^t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have inc : x*(L^(t+1)-H^(t+1)) = x*(L^t-H^t)+(L^(t+1)+H^(t+1))/2 := by
        simp only [pow_succ]
        linear_combination L^t * hL + H^t * hH
      rw [inc,Nat.cast_succ]
      linarith [means (t+1)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ x*(L^r-H^r) := bound r
    _ = _ := by
      change x*((x/(x-1/2))^r-(x/(x+1/2))^r) = _
      rw [div_pow, div_pow, pow_succ]
      ring

/-- A finite tail bound beyond d. 3d ≤ 4r suffices at exponent r+1. -/
theorem tail_bound (d r t : ℕ) (hd : 0 < d) (hc : 3*d ≤ 4*r) :
    (∑ i ∈ range t, (1:ℚ)/((d:ℚ)+i+1)^(r+1)) < 1/(d:ℚ)^(r+1) := by
  have hD : 0 < (d:ℚ) := by exact_mod_cast hd
  have hR : 0 < (r:ℚ) := by exact_mod_cast (by omega : 0 < r)
  have hcomp : 3*(d:ℚ) ≤ 4*r := by exact_mod_cast hc
  have est (n : ℕ) :
      (r:ℚ)*(∑ i ∈ range n, (1:ℚ)/((d:ℚ)+i+1)^(r+1)) ≤
        1/((d:ℚ)+1/2)^r - 1/((d:ℚ)+n+1/2)^r := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := midpoint_step ((d:ℚ)+n+1) (by linarith [Nat.cast_nonneg (α := ℚ) n]) r
      rw [show (d:ℚ)+n+1-1/2 = d+n+1/2 by ring] at hs
      rw [sum_range_succ, mul_add, Nat.cast_succ]
      rw [show (d:ℚ)+((n:ℚ)+1)+1/2 = d+n+1+1/2 by ring]
      rw [mul_one_div]
      linarith only [ih,hs]
  have loss : 0 < 1/((d:ℚ)+t+1/2)^r := by positivity
  have total := lt_of_le_of_lt (est t) (sub_lt_self _ loss)
  have hrange : -2 ≤ 1/(2*(d:ℚ)) := le_trans (by norm_num) (by positivity : 0 ≤ 1/(2*(d:ℚ)))
  have hb := one_add_mul_le_pow (a := 1/(2*(d:ℚ))) hrange r
  have hpoly : 2*(d:ℚ)^2 ≤ (r:ℚ)*(2*d+r) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcomp) (show 0 ≤ 4*(r:ℚ)+11*d by positivity),
      sq_nonneg (d:ℚ)]
  have h1 : (d:ℚ) ≤ r*(1+(r:ℚ)*(1/(2*(d:ℚ)))) := by
    field_simp
    nlinarith only [hpoly]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hb hR.le)
  rw [show 1 + 1/(2*(d:ℚ)) = ((d:ℚ)+1/2)/d by field_simp, div_pow] at h2
  have hp : (d:ℚ)^(r+1) ≤ r*((d:ℚ)+1/2)^r := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h2
    simpa [pow_succ, mul_comm] using h2
  have inv : 1/((d:ℚ)+1/2)^r ≤ r/(d:ℚ)^(r+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa using hp
  have s := total.trans_le inv
  rwa [← mul_one_div (r:ℚ) ((d:ℚ)^(r+1)), mul_lt_mul_iff_right₀ hR] at s

private abbrev wt (k d : ℕ) : ℚ := 1/(d:ℚ)^k

private theorem cubic_without_six (s : Finset ℕ) (N : ℕ)
    (hs : ∀ i ∈ s, 3 < i ∧ i ≠ 6 ∧ i < N) : (∑ i ∈ s, wt 3 i) < 1/27 := by
  have tail (t : ℕ) : (∑ i ∈ range t, 1/((8:ℚ)+i)^3) ≤ 1/98 - 1/(2*(7+(t:ℚ))^2) := by
    induction t with
    | zero => norm_num
    | succ n ih =>
      have step : 1/((8:ℚ)+n)^3 ≤ 1/(2*(7+(n:ℚ))^2)-1/(2*(7+((n:ℚ)+1))^2) := by
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℚ) n, sq_nonneg (n:ℚ)]
      rw [sum_range_succ,Nat.cast_succ]
      linarith
  have sub : s ⊆ ({4,5,7} : Finset ℕ) ∪ Ico 8 N := by
    intro i hi
    obtain ⟨hl,h6,hu⟩ := hs i hi
    simp only [mem_union,mem_insert,mem_singleton,mem_Ico]
    omega
  have dis : Disjoint ({4,5,7} : Finset ℕ) (Ico 8 N) := by
    apply disjoint_left.mpr
    intro i hi hr
    simp only [mem_insert,mem_singleton] at hi
    have := (mem_Ico.mp hr).1
    omega
  have z := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by unfold wt; positivity : ∀ i ∈
    ({4,5,7} : Finset ℕ) ∪ Ico 8 N, i ∉ s → 0 ≤ wt 3 i)
  rw [sum_union dis,sum_Ico_eq_sum_range] at z
  have pref : (∑ i ∈ ({4,5,7} : Finset ℕ), wt 3 i) = 1/64+1/125+1/343 := by norm_num [wt]
  rw [pref] at z
  simp only [wt,Nat.cast_add,Nat.cast_ofNat] at z
  have ht := tail (N-8)
  have loss : 0 < (1:ℚ)/(2*(7+((N-8:ℕ):ℚ))^2) := by positivity
  linarith only [z,ht,loss]

private theorem cmp_missing (m n d r : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 2 ≤ r+1)
    (hd : d ∣ n) (hmiss : ¬ d ∣ m) (hc : 3*d ≤ 4*r ∨ d = 3 ∧ r = 2)
    (hsmall : ∀ j, j ∣ m → ¬ j ∣ n → d < j) : F (r+1) m < F (r+1) n := by
  let s := m.divisors.erase 1
  let t := n.divisors.erase 1
  let c := s ∩ t
  have cs : c ⊆ s := inter_subset_left
  have ct : c ⊆ t := inter_subset_right
  have hd₀ := Nat.pos_of_dvd_of_pos hd hn
  have hd₁ : d ≠ 1 := fun he => hmiss (he ▸ one_dvd m)
  have ht : d ∈ t := mem_erase.mpr ⟨hd₁,Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩⟩
  have hds : d ∉ s := fun h => hmiss (Nat.mem_divisors.mp (mem_erase.mp h).2).1
  have left : s \ c ⊆ Ico (d+1) (m+1) := by
    intro j hj
    obtain ⟨hj,hjc⟩ := mem_sdiff.mp hj
    obtain ⟨h1,hmj⟩ := mem_erase.mp hj
    have hjm := (Nat.mem_divisors.mp hmj).1
    have hjn : ¬j ∣ n := fun he =>
        hjc (mem_inter.mpr ⟨hj,mem_erase.mpr ⟨h1,Nat.mem_divisors.mpr ⟨he,hn.ne'⟩⟩⟩)
    exact mem_Ico.mpr ⟨hsmall _ hjm hjn, Nat.lt_succ_of_le (Nat.le_of_dvd hm hjm)⟩
  have bound : (∑ i ∈ s \ c, wt (r+1) i) < wt (r+1) d := by
    rcases hc with hc | ⟨rfl,rfl⟩
    · calc
        _ ≤ ∑ i ∈ Ico (d+1) (m+1), wt (r+1) i :=
          sum_le_sum_of_subset_of_nonneg left (fun _ _ _ => by unfold wt; positivity)
        _ = ∑ i ∈ range (m+1-(d+1)), 1/((d:ℚ)+i+1)^(r+1) := by
          rw [sum_Ico_eq_sum_range]
          apply sum_congr rfl
          intro i _
          unfold wt
          push_cast
          ring_nf
        _ < _ := tail_bound _ _ _ hd₀ hc
    · apply cubic_without_six _ (m+1)
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp (left hi)
      have him := (Nat.mem_divisors.mp (mem_erase.mp (mem_sdiff.mp hi).1).2).1
      exact ⟨hl,fun he => hmiss ((by decide : 3 ∣ 6).trans (he ▸ him)),hu⟩
  have ge := single_le_sum (f := wt (r+1)) (fun i (_ : i ∈ t \ c) => by unfold wt; positivity)
    (mem_sdiff.mpr ⟨ht,fun h => hds (mem_inter.mp h).1⟩ : d ∈ t \ c)
  have sm := sum_sdiff cs (f := wt (r+1))
  have sn := sum_sdiff ct (f := wt (r+1))
  simp only [F, fract_eq_divisor_tail _ _ hm hk, fract_eq_divisor_tail _ _ hn hk]
  change (∑ i ∈ s, wt (r+1) i) < ∑ i ∈ t, wt (r+1) i
  linarith only [bound,ge,sm,sn]

/-- Equality forces identical divisibility tests up to max(k, floor(4(k−1)/3)). -/
theorem same_small_divisors (m n k j : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 2 ≤ k)
    (h : F k m = F k n) (hj : j ≤ max k (4*(k-1)/3)) : j ∣ m ↔ j ∣ n := by
  classical
  by_contra bad
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have ex : ∃ d, ¬(d ∣ m ↔ d ∣ n) := ⟨j,bad⟩
  let d := Nat.find ex
  have hd : ¬(d ∣ m ↔ d ∣ n) := Nat.find_spec ex
  have hbound : d ≤ j := Nat.find_min' ex bad
  have htwo : ¬(d = 2 ∧ r = 1) := by
    rintro ⟨hd2,rfl⟩
    rw [hd2] at hd
    by_cases h2 : 2 ∣ m
    · have h2n : ¬2 ∣ n := fun zz => hd ⟨fun _ => zz,fun _ => h2⟩
      have hon : Odd n := Nat.odd_iff.mpr (by omega)
      exact (Separation.odd_lt_even n m 2 hon hm h2 (by decide)).ne h.symm
    · have h2n : 2 ∣ n := by tauto
      have hom : Odd m := Nat.odd_iff.mpr (by omega)
      exact (Separation.odd_lt_even m n 2 hom hn h2n (by decide)).ne h
  have hc : 3*d ≤ 4*r ∨ d = 3 ∧ r = 2 := by omega
  have smaller (i : ℕ) (hi : i < d) : i ∣ m ↔ i ∣ n := by
    by_contra hh
    exact Nat.find_min ex hi hh
  by_cases hm' : d ∣ m
  · have hn' : ¬d ∣ n := fun z => hd ⟨fun _ => z,fun _ => hm'⟩
    apply (cmp_missing n m d r hn hm hk hm' hn' hc ?_).ne h.symm
    intro i hi hj'
    rcases lt_trichotomy i d with hi' | rfl | hi'
    · exact (hj' ((smaller i hi').mpr hi)).elim
    · exact (hn' hi).elim
    · exact hi'
  · have hn' : d ∣ n := by tauto
    apply (cmp_missing m n d r hm hn hk hn' hm' hc ?_).ne h
    intro i hi hj'
    rcases lt_trichotomy i d with hi' | rfl | hi'
    · exact (hj' ((smaller i hi').mp hi)).elim
    · exact (hm' hi).elim
    · exact hi'

end DivisorPilot.Rigidity

-- SupportMass
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

def mass (k : ℕ) (s : Finset ℕ) (y : ℕ → ℕ) : ℚ := ∑ q ∈ s, 1/(y q:ℚ)^k

def firstPower (n m q : ℕ) := q^(min (n.factorization q) (m.factorization q)+1)

theorem first_on {q n m : ℕ} (hq : q ∈ rising n m) :
    firstPower n m q = q^(m.factorization q+1) := by
  rw [firstPower,min_eq_right (mem_rising.mp hq).le]

theorem first_swap (n m : ℕ) : firstPower m n = firstPower n m := by
  funext q
  simp only [firstPower,min_comm]

theorem first_base (q n m : ℕ) : q ≤ firstPower n m q := by
  apply Nat.le_self_pow (by omega) q

theorem prod_loss (s : Finset ℕ) (f : ℕ → ℚ) (one : ∀ q ∈ s, 1 ≤ f q) :
    1-(∏ q ∈ s, f q)⁻¹ ≤ ∑ q ∈ s, (1-(f q)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s absent ih =>
    have a := one q (mem_insert_self ..)
    have os := fun r (hr : r ∈ s) => one r (mem_insert_of_mem hr)
    have b := one_le_prod₀ os
    have A := inv_le_one_of_one_le₀ a
    have B := inv_le_one_of_one_le₀ b
    rw [prod_insert absent,sum_insert absent,mul_inv_rev]
    nlinarith only [ih os,mul_nonneg (sub_nonneg.mpr A) (sub_nonneg.mpr B)]

theorem side_loss_le_mass {n m k : ℕ} (hk : 0 < k) :
    1-(side k n m)⁻¹ ≤ mass k (rising n m) (firstPower n m) := by
  apply (prod_loss _ _ (fun q hq => (jump_one_lt
    (one_lt_pow₀ (rising_prime hq).one_lt hk.ne') (mem_rising.mp hq)).le)).trans
  apply sum_le_sum
  intro q hq
  have pr := rising_prime hq
  let J := jump (q^k) (m.factorization q) (n.factorization q)
  let A : ℚ := (firstPower n m q:ℚ)^k
  have hA : 1 < A := by
    dsimp only [A]
    exact one_lt_pow₀ (by exact_mod_cast pr.one_lt.trans_le (first_base q n m)) hk.ne'
  have hJ : 0 < J := zero_lt_one.trans
      (jump_one_lt (one_lt_pow₀ pr.one_lt hk.ne') (mem_rising.mp hq))
  have cap := jump_lt (one_lt_pow₀ pr.one_lt hk.ne') (mem_rising.mp hq).le
  have fp : ((q^k:ℕ):ℚ)^(m.factorization q+1) = A := by
    simp only [A,first_on hq,Nat.cast_pow,←pow_mul,Nat.mul_comm k]
  rw [fp] at cap
  change J < 1+1/(A-1) at cap
  have mulcap := (lt_div_iff₀ (sub_pos.mpr hA)).mp (show J-1 < 1/(A-1) by linarith)
  change 1-J⁻¹ ≤ 1/A
  rw [←one_div]
  field_simp
  linarith only [mulcap]

def changed (n m : ℕ) := rising n m ∪ rising m n

theorem changed_prime {q n m : ℕ} (h : q ∈ changed n m) : q.Prime :=
  (mem_union.mp h).elim rising_prime rising_prime

theorem both_loss {n m k : ℕ} (hk : 0 < k) (eqn : side k n m = side k m n) :
    2*(1-(side k m n)⁻¹) ≤ mass k (changed n m) (firstPower n m) := by
  have dis : Disjoint (rising n m) (rising m n) := by
    apply disjoint_left.mpr
    intro q h g
    exact (mem_rising.mp h).not_ge (mem_rising.mp g).le
  have a := side_loss_le_mass (n:=n) (m:=m) hk
  have b := side_loss_le_mass (n:=m) (m:=n) hk
  rw [eqn] at a
  rw [first_swap n m] at b
  unfold mass at *
  rw [changed,sum_union dis]
  linarith

private def sieveDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

/-- A finite trial-division sieve. Additional composite survivors, for a
large cutoff, only increase the bound. -/
def eligible (q : ℕ) := decide (2 ≤ q) && sieveDivisors.all (fun d => decide (q = d ∨ ¬d ∣ q))

private theorem eligible_prime {q : ℕ} (pr : q.Prime) : eligible q = true := by
  simp only [eligible,decide_eq_true pr.two_le,Bool.true_and,List.all_eq_true,decide_eq_true_eq]
  have all : ∀ d ∈ sieveDivisors, d ≠ 1 := by decide
  intro d mem
  by_cases h : d ∣ q
  · exact Or.inl (((Nat.dvd_prime pr).mp h).resolve_left (all d mem)).symm
  · exact Or.inr h

/-- A zero entry forbids that prime. Nonzero entries lower-bound the first power. -/
def cell (D e : ℕ) (low : ℕ → ℕ) (q : ℕ) : ℕ :=
  if eligible q = true ∧ low q ≠ 0 then (D-1)/(low q)^e+1 else 0

def capPrefix (D e : ℕ) (low : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | N+1 => capPrefix D e low N + cell D e low N

private theorem capPrefix_sum (D e N : ℕ) (low : ℕ → ℕ) :
    (∑ q ∈ range N, cell D e low q) = capPrefix D e low N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sum_range_succ,ih,capPrefix]

private theorem cell_bound {q e D : ℕ} {low : ℕ → ℕ} (pr : q.Prime) (pos : 0 < low q)
    (hD : 0 < D) : 1/(low q:ℚ)^e ≤ (cell D e low q:ℚ)/D := by
  have powpos := pow_pos pos e
  have hdiv := Nat.mod_lt (D-1) powpos
  have eq := Nat.mod_add_div (D-1) ((low q)^e)
  have integer : D ≤ ((D-1)/(low q)^e+1)*(low q)^e := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm]
    omega
  rw [cell,ite_eq_left ⟨eligible_prime pr,pos.ne'⟩]
  apply (div_le_div_iff₀ (by exact_mod_cast powpos) (by exact_mod_cast hD)).mpr
  simpa only [one_mul] using
      (show (D:ℚ) ≤ (((D-1)/(low q)^e+1:ℕ):ℚ)*(low q:ℚ)^e by exact_mod_cast integer)

private theorem square_tail (N t : ℕ) (hN : 2 ≤ N) :
    (∑ i ∈ range t, 1/((N:ℚ)+i)^2) ≤ 1/((N:ℚ)-1)-1/((N:ℚ)+t-1) := by
  have hh : 2 ≤ (N:ℚ) := by exact_mod_cast hN
  induction t with
  | zero => simp
  | succ i ih =>
    have ii := Nat.cast_nonneg (α:=ℚ) i
    have a : 0 < (N:ℚ)+i-1 := by linarith
    have b : 0 < (N:ℚ)+i := by linarith
    have step : 1/((N:ℚ)+i)^2 ≤ 1/((N:ℚ)+i-1)-1/((N:ℚ)+i) := by
      field_simp
      linarith
    rw [sum_range_succ,Nat.cast_succ,show (N:ℚ)+((i:ℚ)+1)-1 = N+i by ring]
    linarith only [ih,step]

/-- The finite head is rounded upwards. The full tail is bounded uniformly
over every finite set of primes and all possible exponents. -/
theorem mass_certificate {s : Finset ℕ} {y low : ℕ → ℕ} {N e D : ℕ}
    (hN : 2 ≤ N) (he : 2 ≤ e) (hD : 0 < D) (prime : ∀ q ∈ s, q.Prime)
    (base : ∀ q ∈ s, q ≤ y q)
    (head : ∀ q ∈ s, q < N → 0 < low q ∧ low q ≤ y q) :
    mass e s y ≤ (capPrefix D e low N:ℚ)/D + 1/(((N:ℚ)-1)*(N:ℚ)^(e-2)) := by
  let a := s.filter (· < N)
  let b := s \ a
  have sub : a ⊆ s := filter_subset ..
  have headSum : (∑ q ∈ a, 1/(y q:ℚ)^e) ≤ (capPrefix D e low N:ℚ)/D := by
    calc
      _ ≤ ∑ q ∈ a, (cell D e low q:ℚ)/D := by
        apply sum_le_sum
        intro q hq
        obtain ⟨mem,cut⟩ := mem_filter.mp hq
        obtain ⟨pos,le⟩ := head q mem cut
        exact (one_div_le_one_div_of_le (by exact_mod_cast pow_pos pos e)
          (by exact_mod_cast Nat.pow_le_pow_left le e)).trans (cell_bound (prime q mem) pos hD)
      _ ≤ ∑ q ∈ range N, (cell D e low q:ℚ)/D := sum_le_sum_of_subset_of_nonneg
        (fun q hq => mem_range.mpr (mem_filter.mp hq).2) (fun _ _ _ => by positivity)
      _ = _ := by simp only [div_eq_mul_inv,←sum_mul,←Nat.cast_sum,capPrefix_sum]
  let top := N+s.sup id+1
  have inTail : b ⊆ Ico N top := by
    intro q hq
    obtain ⟨mem,no⟩ := mem_sdiff.mp hq
    have ge : N ≤ q := by by_contra! h; exact no (mem_filter.mpr ⟨mem,h⟩)
    have bound : q ≤ s.sup id := le_sup (f:=id) mem
    exact mem_Ico.mpr ⟨ge,by dsimp [top]; omega⟩
  have NN : 0 < (N:ℚ) := by exact_mod_cast (by omega : 0 < N)
  have W := pow_pos NN (e-2)
  have tail : (∑ q ∈ b, 1/(y q:ℚ)^e)*(N:ℚ)^(e-2) ≤ 1/((N:ℚ)-1) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ q ∈ b, 1/(q:ℚ)^2 := by
        apply sum_le_sum
        intro q hq
        have ge := (mem_Ico.mp (inTail hq)).1
        have pr := prime q (mem_sdiff.mp hq).1
        have yq := base q (mem_sdiff.mp hq).1
        have yPos : 0 < (y q:ℚ) := by exact_mod_cast pr.pos.trans_le yq
        have qPos : 0 < (q:ℚ) := by exact_mod_cast pr.pos
        have le : (N:ℚ)^(e-2)*(q:ℚ)^2 ≤ (y q:ℚ)^(e-2)*(y q:ℚ)^2 := by
          exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left (ge.trans yq) (e-2))
            (by exact_mod_cast Nat.pow_le_pow_left yq 2) (by positivity) (by positivity)
        rw [show (y q:ℚ)^e = (y q:ℚ)^(e-2)*(y q:ℚ)^2 by rw [←pow_add,Nat.sub_add_cancel he]]
        field_simp
        linarith only [le]
      _ ≤ ∑ q ∈ Ico N top, 1/(q:ℚ)^2 :=
        sum_le_sum_of_subset_of_nonneg inTail (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.cast_add]
        have lower : 0 < (N:ℚ)+(top-N:ℕ)-1 := by
          have nonneg := Nat.cast_nonneg (α:=ℚ) (top-N)
          have two : 2 ≤ (N:ℚ) := by exact_mod_cast hN
          linarith
        linarith [square_tail N (top-N) hN,one_div_pos.mpr lower]
  have norm := (le_div_iff₀ W).mpr tail
  rw [div_div] at norm
  have eq := sum_sdiff sub (f:=fun q => 1/(y q:ℚ)^e)
  change (∑ q ∈ b, _) + _ = mass e s y at eq
  linarith only [eq,headSum,norm]

end DivisorPilot.EulerRatio

-- SupportShared
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

theorem loss_of_gap {X B : ℚ} (b : 0 < B) (gap : 1/B ≤ X-1) : 1/(B+1) ≤ 1-X⁻¹ := by
  have a : 0 < 1+1/B := by positivity
  have le := one_div_le_one_div_of_le a (by linarith : 1+1/B ≤ X)
  have eq : 1/(1+1/B) = 1-1/(B+1) := by field_simp; ring
  rw [eq,one_div] at le
  linarith

end DivisorPilot.EulerRatio

-- SupportGrid
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

def alignedProduct (k n m : ℕ) := ∏ q ∈ rising n m, alignedBlock k n m q

def exceptionNumerator (k p n m : ℕ) := geom (p^k) (n.factorization p+1)*otherBlocks k p n m

theorem powers_pos (k n m : ℕ) : 0 < powers k n m :=
  prod_pos fun _ hq => pow_pos (pow_pos (rising_prime hq).pos _) _

private theorem step_clear {Q a b h : ℕ} (pos : 0 < Q) (inc : a ≤ b) (len : b+1 = (a+1)*h) :
    jump Q a b * ((Q^(b-a):ℕ):ℚ) = geom (Q^(a+1)) h := by
  have pq : 0 < (Q:ℚ) := by exact_mod_cast pos
  have pg : 0 < (geom Q (a+1):ℚ) := by exact_mod_cast geom_succ_pos Q a
  unfold jump factor
  rw [len,geom_chunks,Nat.cast_mul,Nat.cast_pow,show (Q:ℚ)^b = (Q:ℚ)^a*(Q:ℚ)^(b-a) by
    rw [←pow_add,Nat.add_sub_of_le inc]]
  field_simp

theorem aligned_ratio {Q a b h : ℕ} (pos : 0 < Q) (inc : a < b) (len : b+1 = (a+1)*h) :
    jump Q a b = factor (Q^(a+1)) (h-1) := by
  have hpos : 0 < h := by
    by_contra! bad
    have z : h = 0 := by omega
    simp [z] at len
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have clear := step_clear pos inc.le len
  rw [Nat.mul_succ] at len
  have sub : b-a = (a+1)*j := by omega
  rw [sub,pow_mul] at clear
  simp only [Nat.succ_sub_one,factor,←Nat.cast_pow]
  apply (eq_div_iff (by exact_mod_cast (pow_pos (pow_pos pos _) j).ne')).mpr
  exact clear

theorem factor_mono {Q i j : ℕ} (two : 1 < Q) (le : i ≤ j) : factor Q i ≤ factor Q j := by
  rcases le.eq_or_lt with rfl|lt
  · rfl
  · have x := jump_one_lt two lt
    rw [jump,lt_div_iff₀ (factor_pos (zero_lt_one.trans two) i),one_mul] at x
    exact x.le

theorem jump_le_side {n m k q : ℕ} (hk : 0 < k) (hq : q ∈ rising n m) :
    jump (q^k) (m.factorization q) (n.factorization q) ≤ side k n m := by
  let f := fun r => jump (r^k) (m.factorization r) (n.factorization r)
  have ge (r : ℕ) (hr : r ∈ rising n m) : 1 ≤ f r :=
    (jump_one_lt (one_lt_pow₀ (rising_prime hr).one_lt hk.ne') (mem_rising.mp hr)).le
  change f q ≤ ∏ r ∈ rising n m, f r
  rw [←mul_prod_erase _ f hq]
  exact le_mul_of_one_le_right (zero_le_one.trans (ge q hq))
      (one_le_prod₀ (fun r hr => ge r (mem_of_mem_erase hr)))

theorem first_aligned_jump {k n m q : ℕ} (hk : 0 < k) (hq : q ∈ rising n m)
    (align : m.factorization q+1 ∣ n.factorization q+1) :
    1+1/(firstPower n m q:ℚ)^k ≤ jump (q^k) (m.factorization q) (n.factorization q) := by
  obtain ⟨h,len⟩ := align
  have inc := mem_rising.mp hq
  have h2 : 2 ≤ h := by by_contra! small; interval_cases h <;> simp_all
  have Q := one_lt_pow₀ (rising_prime hq).one_lt hk.ne'
  have pow := one_lt_pow₀ Q (show m.factorization q+1 ≠ 0 by omega)
  have low := factor_mono pow (show 1 ≤ h-1 by omega)
  have same : ((q^k)^(m.factorization q+1):ℕ) = (firstPower n m q)^k := by
    rw [first_on hq,←pow_mul,←pow_mul,Nat.mul_comm]
  have one : factor ((q^k)^(m.factorization q+1)) 1 = 1+1/(firstPower n m q:ℚ)^k := by
    have pos : 0 < (firstPower n m q:ℚ)^k := by
      exact_mod_cast pow_pos ((rising_prime hq).pos.trans_le (first_base q n m)) k
    rw [same,factor]
    simp only [geom,sum_range_succ,sum_range_zero,pow_zero,
        pow_one,zero_add,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    field_simp
    ring
  rw [one,←aligned_ratio (zero_lt_one.trans Q) inc len] at low
  exact low

theorem first_jump_lower {k n m q : ℕ} (hk : 0 < k) (hq : q ∈ rising n m)
    (align : m.factorization q+1 ∣ n.factorization q+1) :
    1+1/(firstPower n m q:ℚ)^k ≤ side k n m :=
  (first_aligned_jump hk hq align).trans (jump_le_side hk hq)

theorem aligned_side_clear {k n m : ℕ} (align : aligned n m) :
    side k n m * (powers k n m:ℚ) = alignedProduct k n m := by
  unfold side powers alignedProduct
  rw [Nat.cast_prod,Nat.cast_prod,←prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  obtain ⟨h,len⟩ := align q hq
  rw [block_eq len]
  exact step_clear (pow_pos (rising_prime hq).pos _) (mem_rising.mp hq).le len

/-- The same integer offset is present in both exact *integer* Euler balances. -/
theorem collision_grid {p n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k)
    (H : OneException p n m) (hit : F k n = F k m) :
    ∃ j : ℕ, 0 < j ∧ side k m n = 1+(j:ℚ)/((p:ℚ)^k+1) ∧
      exceptionNumerator k p n m = (p^k+1+j)*powers k n m ∧
      (p^k+1)*alignedProduct k m n = (p^k+1+j)*powers k m n := by
  let B := p^k+1
  have bpos : 0 < (B:ℚ) := by dsimp [B]; positivity
  obtain ⟨v,hv⟩ := positive_powers_dvd hn hm hk H hit
  change exceptionNumerator k p n m = powers k n m*v at hv
  have eq := (collision_iff_sides hn hm hk).mp hit
  have e := cleared_positive (k:=k) H
  change side k n m * _ = (exceptionNumerator k p n m:ℚ) / B at e
  rw [eq,hv,Nat.cast_mul] at e
  have A : 0 < (powers k n m:ℚ) := by exact_mod_cast powers_pos k n m
  have grid : side k m n * (B:ℚ) = v := by
    have cross := (eq_div_iff bpos.ne').mp e
    apply mul_left_cancel₀ A.ne'
    calc
      _ = side k m n * (powers k n m:ℚ) * B := by ring
      _ = _ := cross
  have gt := side_one_lt (by omega : 0 < k) (opposite_nonempty hn hm hk hit ⟨p,H.rises⟩)
  have diff : B < v := by
    exact_mod_cast (show (B:ℚ) < v by nlinarith only [grid,mul_pos (sub_pos.mpr gt) bpos])
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le diff.le
  refine ⟨j,by omega,?_,by rw [hv,hj,mul_comm],?_⟩
  · rw [hj] at grid
    simp only [B,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at grid
    have nz : (p:ℚ)^k+1 ≠ 0 := by positivity
    field_simp
    linarith only [grid]
  · have neg := aligned_side_clear (k:=k) H.reverse
    have hrat : (B:ℚ)*alignedProduct k m n = (v:ℚ)*powers k m n := by
      rw [←neg,←grid]; ring
    rw [hj] at hrat
    exact_mod_cast hrat

theorem first_lower_changed {n m k p q : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k)
    (H : OneException p n m) (hit : F k n = F k m) (mem : q ∈ changed n m) (ne : q ≠ p) :
    1+1/(firstPower n m q:ℚ)^k ≤ side k m n := by
  rcases mem_union.mp mem with h|h
  · rw [←(collision_iff_sides hn hm hk).mp hit]
    exact first_jump_lower (by omega) h (H.other q h ne)
  · have e := first_jump_lower (by omega : 0 < k) h (H.reverse q h)
    rwa [first_swap n m] at e

theorem first_shared {q n m : ℕ} (hn : 0 < n) (hm : 0 < m) (mem : q ∈ changed n m)
    (same : q ∣ n ↔ q ∣ m) : q^2 ≤ firstPower n m q := by
  have pr := changed_prime mem
  have divides : q ∣ n ∧ q ∣ m := by
    have inOne : q ∣ n ∨ q ∣ m := by
      rcases mem_union.mp mem with h|h
      · exact Or.inl (Nat.dvd_of_mem_primeFactors (by
         rw [←Nat.support_factorization,Finsupp.mem_support_iff]; have := mem_rising.mp h; omega))
      · exact Or.inr (Nat.dvd_of_mem_primeFactors (by
         rw [←Nat.support_factorization,Finsupp.mem_support_iff]; have := mem_rising.mp h; omega))
    exact inOne.elim (fun z => ⟨z,same.mp z⟩) (fun z => ⟨same.mpr z,z⟩)
  have a := (pr.pow_dvd_iff_le_factorization hn.ne' (k:=1)).mp (by simpa using divides.1)
  have b := (pr.pow_dvd_iff_le_factorization hm.ne' (k:=1)).mp (by simpa using divides.2)
  exact Nat.pow_le_pow_right pr.pos (by omega)

theorem first_next {n m q e : ℕ} (pr : q.Prime) (le : q^e ≤ firstPower n m q)
    (ne : firstPower n m q ≠ q^e) : q^(e+1) ≤ firstPower n m q := by
  apply Nat.pow_le_pow_right pr.pos
  by_contra! bad
  exact ne (le_antisymm (Nat.pow_le_pow_right pr.pos (by omega)) le)

theorem exceptional_first {p n m : ℕ} (H : OneException p n m) : firstPower n m p = p^2 := by
  rw [first_on H.rises,H.lower]

theorem prime_in_powers {t k n m : ℕ} (pr : t.Prime) (dv : t ∣ powers k n m) : t ∈ rising n m := by
  obtain ⟨q,hq,h⟩ := (pr.prime.dvd_finsetProd_iff _).mp dv
  have same := ((Nat.dvd_prime (rising_prime hq)).mp
      (pr.dvd_of_dvd_pow (pr.dvd_of_dvd_pow h))).resolve_left pr.ne_one
  exact same ▸ hq

/-- Every prime in the reduced denominator must occur as a decreasing base. -/
theorem denominator_base {p n m k t : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k)
    (H : OneException p n m) (hit : F k n = F k m) (pr : t.Prime) (dv : t ∣ (side k m n).den) :
    t ∈ rising m n := by
  have divides := dv.trans
      ((Nat.dvd_gcd_iff.mp (single_exception_den hn hm hk hit H.rises H.other H.reverse)).2)
  exact prime_in_powers pr divides

end DivisorPilot.EulerRatio

-- FiveSquare
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation
set_option maxRecDepth 16384

private def coarseLow (q : ℕ) := if q = 2 then 4 else if q = 5 then 25 else q

private def oddLow (q : ℕ) := if q = 2 then 0 else if q = 3 then 9 else if q = 5 then 25 else q

private theorem coarse {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) : mass 2 (changed n m) (firstPower n m) < 8/30 := by
  have head (q : ℕ) (mem : q ∈ changed n m) (_ : q < 47) :
      0 < coarseLow q ∧ coarseLow q ≤ firstPower n m q := by
    have pr := changed_prime mem
    unfold coarseLow
    split_ifs with h h
    · subst q
      exact ⟨by decide,first_shared hn hm mem
          (Rigidity.same_small_divisors n m 2 2 hn hm (by decide) hit (by decide))⟩
    · subst q; exact ⟨by decide,(exceptional_first H).ge⟩
    · exact ⟨pr.pos,first_base ..⟩
  have ub := mass_certificate (e:=2) (D:=10000000) (by decide : 2 ≤ 47) (by decide) (by decide)
    (fun _ h => changed_prime h) (fun _ _ => first_base ..) head
  rw [show capPrefix 10000000 2 coarseLow 47 = 2220179 by decide] at ub
  exact ub.trans_lt (by norm_num)

private theorem odd_five_bound {a b : ℕ} (no2 : 2 ∉ rising a b)
    (at3 : 3 ∈ rising a b → 9 ≤ firstPower a b 3) (at5 : 25 ≤ firstPower a b 5) :
    mass 2 (rising a b) (firstPower a b) < 1/14 := by
  have head (q : ℕ) (hq : q ∈ rising a b)
      (_ : q < 211) : 0 < oddLow q ∧ oddLow q ≤ firstPower a b q := by
    unfold oddLow
    split_ifs with h h h
    · subst q; exact (no2 hq).elim
    · subst q; exact ⟨by decide,at3 hq⟩
    · subst q; exact ⟨by decide,at5⟩
    · exact ⟨(rising_prime hq).pos,first_base ..⟩
  have ub := mass_certificate (e:=2) (D:=10000000) (by decide : 2 ≤ 211) (by decide) (by decide)
    (fun _ h => rising_prime h) (fun _ _ => first_base ..) head
  rw [show capPrefix 10000000 2 oddLow 211 = 643362 by decide] at ub
  exact ub.trans_lt (by norm_num)

private theorem grid_two_impossible {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (x : side 2 m n = 14/13) : False := by
  have eq := (collision_iff_sides hn hm (by decide : 2 ≤ 2)).mp hit
  have nine (h : 3 ∈ changed n m) : 9 ≤ firstPower n m 3 := by
    apply first_next (e:=1) Nat.prime_three (by simpa using first_base 3 n m)
    intro bad
    have z := first_lower_changed hn hm (by decide : 2 ≤ 2) H hit h (by decide)
    rw [bad,x] at z
    norm_num at z
  have gap : 1/14 ≤ 1-(side 2 m n)⁻¹ := by rw [x]; norm_num
  have five : 25 ≤ firstPower n m 5 := (exceptional_first H).ge
  by_cases two : 2 ∈ rising n m
  · have no2 : 2 ∉ rising m n := fun h => (mem_rising.mp two).not_ge (mem_rising.mp h).le
    have ub := odd_five_bound no2
        (fun h => by rw [first_swap n m]; exact nine (mem_union_right _ h))
      (by rw [first_swap n m]; exact five)
    exact ub.not_ge (gap.trans (side_loss_le_mass (by decide : 0 < 2)))
  · have ub := odd_five_bound two (fun h => nine (mem_union_left _ h)) five
    rw [←eq] at gap
    exact ub.not_ge (gap.trans (side_loss_le_mass (by decide : 0 < 2)))

private theorem grid_three_impossible {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (x : side 2 m n = 29/26)
    (pay : exceptionNumerator 2 5 n m = 29*powers 2 n m) : False := by
  have eq := (collision_iff_sides hn hm (by decide : 2 ≤ 2)).mp hit
  have two := denominator_base hn hm (by decide : 2 ≤ 2) H hit Nat.prime_two (by rw [x]; norm_num)
  have no2 : 2 ∉ rising n m := fun h => (mem_rising.mp h).not_ge (mem_rising.mp two).le
  have new3 : 3 ∈ rising n m ∧ m.factorization 3 = 0 := by
    by_contra bad
    have nine (h : 3 ∈ rising n m) : 9 ≤ firstPower n m 3 := by
      have old : 0 < m.factorization 3 := Nat.pos_of_ne_zero (fun z => bad ⟨h,z⟩)
      rw [first_on h]
      exact Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ m.factorization 3+1)
    have ub := odd_five_bound no2 nine (exceptional_first H).ge
    have z := (side_loss_le_mass (n:=n) (m:=m) (by decide : 0 < 2)).trans_lt ub
    rw [eq,x] at z
    norm_num at z
  obtain ⟨h3,low⟩ := new3
  have hi : n.factorization 3 = 1 := by
    have inc := mem_rising.mp h3
    by_contra bad
    have mono := factor_mono (by decide : 1 < 9) (by omega : 2 ≤ n.factorization 3)
    have z := jump_le_side (by decide : 0 < 2) h3
    rw [jump,low,factor_zero,div_one,eq,x] at z
    have bad := mono.trans z
    norm_num [factor,geom,sum_range_succ] at bad
  have mem : 3 ∈ (rising n m).erase 5 := mem_erase.mpr ⟨by decide,h3⟩
  have divides : 2 ∣ otherBlocks 2 5 n m := by
    have one : alignedBlock 2 n m 3 = 10 := by simp [alignedBlock,low,hi,geom,sum_range_succ]
    exact (by simpa only [one] using (show 2 ∣ 10 by decide) : 2 ∣ alignedBlock 2 n m 3).trans
        (dvd_prod_of_mem _ mem)
  have even : 2 ∣ exceptionNumerator 2 5 n m := dvd_mul_of_dvd_right divides _
  rw [pay] at even
  exact no2 (prime_in_powers Nat.prime_two
      ((Nat.prime_two.dvd_mul.mp even).resolve_left (by decide)))

/-- The only possible common jump ratio is 27/26, even allowing distinct
supports and unbounded numbers of changed primes on both sides. -/
theorem five_square_ratio {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) :
    side 2 m n = 27/26 ∧ exceptionNumerator 2 5 n m = 27*powers 2 n m ∧
      26*alignedProduct 2 m n = 27*powers 2 m n := by
  obtain ⟨j,pos,x,plus,minus⟩ := collision_grid hn hm (by decide : 2 ≤ 2) H hit
  norm_num at x plus minus
  have j3 : j ≤ 3 := by
    by_contra! big
    have cmp : (4:ℚ) ≤ j := by exact_mod_cast big
    have small := (both_loss (by decide : 0 < 2)
        ((collision_iff_sides hn hm (by decide : 2 ≤ 2)).mp hit)).trans_lt
      (coarse hn hm H hit)
    have gap := loss_of_gap (by norm_num : 0 < (26:ℚ)/4)
      (by rw [x]; linarith : 1/((26:ℚ)/4) ≤ side 2 m n-1)
    norm_num at gap small
    linarith only [gap,small]
  interval_cases j
  · norm_num at x plus minus
    exact ⟨x,plus,minus⟩
  · norm_num at x
    exact (grid_two_impossible hn hm H hit x).elim
  · norm_num at x plus
    exact (grid_three_impossible hn hm H hit x plus).elim

end DivisorPilot.EulerRatio

-- FiveSquareSupport
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

private def baseExp (q : ℕ) : ℕ := if q = 2 then 3 else if q = 3 ∨ q = 5 then 2 else 1

private def raised (t q : ℕ) := if q = t then q^(baseExp q+1) else q^baseExp q

private theorem first_floors {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (q : ℕ) (mem : q ∈ changed n m) : q^baseExp q ≤ firstPower n m q := by
  have x := (five_square_ratio hn hm H hit).1
  by_cases two : q = 2
  · subst q
    have le := first_shared hn hm mem
        (Rigidity.same_small_divisors n m 2 2 hn hm (by decide) hit (by decide))
    apply first_next Nat.prime_two le
    intro eq
    have lb := first_lower_changed hn hm (by decide : 2 ≤ 2) H hit mem (by decide)
    rw [eq,x] at lb
    norm_num at lb
  by_cases three : q = 3
  · subst q
    apply first_next (e:=1) Nat.prime_three (by simpa using first_base 3 n m)
    intro eq
    have lb := first_lower_changed hn hm (by decide : 2 ≤ 2) H hit mem (by decide)
    rw [eq,x] at lb
    norm_num at lb
  by_cases five : q = 5
  · subst q; exact (exceptional_first H).ge
  simpa [baseExp,two,three,five] using first_base q n m

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem raised_cert {t : ℕ} (ht : t = 2 ∨ t = 3 ∨ t = 7 ∨ t = 11) :
    capPrefix 10000000 2 (raised t) 1009 ≤ 723926 := by
  rcases ht with rfl|rfl|rfl|rfl <;> decide

/-- The four first powers are 8, 9, 7, 11. In particular both 7 and 11
must occur on just one input, whether they increase or decrease. -/
theorem five_four_changes {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) {t : ℕ} (ht : t = 2 ∨ t = 3 ∨ t = 7 ∨ t = 11) :
    t ∈ changed n m ∧ firstPower n m t = (if t = 2 then 8 else if t = 3 then 9 else t) := by
  have value : t^baseExp t = (if t = 2 then 8 else if t = 3 then 9 else t) := by
    rcases ht with rfl|rfl|rfl|rfl <;> decide
  rw [←value]
  by_contra bad
  have head (q : ℕ) (mem : q ∈ changed n m)
      (_ : q < 1009) : 0 < raised t q ∧ raised t q ≤ firstPower n m q := by
    have pr := changed_prime mem
    have floor := first_floors hn hm H hit q mem
    unfold raised
    split_ifs with eq
    · subst q
      exact ⟨pow_pos pr.pos _,first_next pr floor (fun z => bad ⟨mem,z⟩)⟩
    · exact ⟨pow_pos pr.pos _,floor⟩
  have ub := mass_certificate (e:=2) (D:=10000000) (by decide : 2 ≤ 1009) (by decide)
    (by decide) (fun _ h => changed_prime h) (fun _ _ => first_base ..) head
  have cert : (capPrefix 10000000 2 (raised t) 1009:ℚ) ≤ 723926 := by exact_mod_cast raised_cert ht
  have hi : mass 2 (changed n m) (firstPower n m) < 2/27 := by
    apply ub.trans_lt
    norm_num
    linarith only [cert]
  have lo := both_loss (by decide : 0 < 2) ((collision_iff_sides hn hm (by decide : 2 ≤ 2)).mp hit)
  rw [(five_square_ratio hn hm H hit).1] at lo
  norm_num at lo
  linarith only [hi,lo]

theorem five_reverse_two_thirteen {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) : 2 ∈ rising m n ∧ 13 ∈ rising m n := by
  have x := (five_square_ratio hn hm H hit).1
  exact ⟨denominator_base hn hm (by decide) H hit Nat.prime_two (by rw [x]; norm_num),
    denominator_base hn hm (by decide) H hit (by decide : Nat.Prime 13) (by rw [x]; norm_num)⟩

end DivisorPilot.EulerRatio

-- FiveSquareThirteen
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def powerCap (k y : ℕ) : ℚ := (1-1/(y:ℚ)^k)⁻¹

private theorem cap_one {k y : ℕ} (hk : 0 < k) (hy : 1 < y) : 1 ≤ powerCap k y := by
  have py := one_lt_pow₀ (by exact_mod_cast hy : (1:ℚ) < y) hk.ne'
  have inv := one_div_lt_one_div_of_lt (by norm_num : (0:ℚ) < 1) py
  rw [div_one] at inv
  change 1 ≤ (1-1/(y:ℚ)^k)⁻¹
  rw [←one_div,le_div_iff₀ (by linarith)]
  linarith [one_div_pos.mpr (zero_lt_one.trans py)]

private theorem jump_cap {q a b k y : ℕ} (pr : q.Prime) (hk : 0 < k) (inc : a ≤ b)
    (hy : 1 < y) (bound : y ≤ q^(a+1)) : jump (q^k) a b ≤ powerCap k y := by
  have j := jump_lt (one_lt_pow₀ pr.one_lt hk.ne') inc
  have py := one_lt_pow₀ (by exact_mod_cast hy : (1:ℚ) < y) hk.ne'
  have ord : (y:ℚ)^k ≤ ((q^k:ℕ):ℚ)^(a+1) := by
    rw [Nat.cast_pow,←pow_mul,Nat.mul_comm,pow_mul,← Nat.cast_pow]
    exact_mod_cast Nat.pow_le_pow_left bound k
  have inv := one_div_le_one_div_of_le (sub_pos.mpr py) (sub_le_sub_right ord 1)
  have rat : 1+1/((y:ℚ)^k-1) = powerCap k y := by
    unfold powerCap
    field_simp [show (y:ℚ)^k-1 ≠ 0 by linarith]
    ring
  rw [←rat]
  linarith only [j,inv]

/-- This multiplicative bound keeps interactions between the small primes
on both sides without specifying their orientations. -/
theorem both_product_cap {n m k : ℕ} {y : ℕ→ℕ} (hk : 0 < k) (eqn : side k n m = side k m n)
    (low : ∀ q ∈ changed n m, 1 < y q ∧ y q ≤ firstPower n m q) :
    (side k m n)^2 ≤ ∏ q ∈ changed n m, powerCap k (y q) := by
  have sideCap (a b : ℕ) (floor : ∀ q ∈ rising a b, 1 < y q ∧ y q ≤ firstPower a b q) :
      side k a b ≤ ∏ q ∈ rising a b, powerCap k (y q) := by
    apply prod_le_prod₀
    · exact fun q h => (zero_lt_one.trans (jump_one_lt
        (one_lt_pow₀ (rising_prime h).one_lt hk.ne') (mem_rising.mp h))).le
    · intro q h
      apply jump_cap (rising_prime h) hk (mem_rising.mp h).le (floor q h).1
      rw [←first_on h]
      exact (floor q h).2
  have a := sideCap n m (fun q h => low q (mem_union_left _ h))
  have b := sideCap m n (by rw [first_swap n m]; exact fun q h => low q (mem_union_right _ h))
  have dis : Disjoint (rising n m) (rising m n) := disjoint_left.mpr
    (fun _ h d => (mem_rising.mp h).not_ge (mem_rising.mp d).le)
  have pos : 0 ≤ side k m n := (prod_pos fun q h => zero_lt_one.trans
    (jump_one_lt (one_lt_pow₀ (rising_prime h).one_lt hk.ne') (mem_rising.mp h))).le
  rw [changed,prod_union dis,pow_two,←eqn]
  rw [eqn] at a ⊢
  exact mul_le_mul a b pos (pos.trans a)

private def floor13 (q : ℕ) :=
  if q = 2 then 8 else if q = 3 then 9 else if q = 5 then 25 else if q = 13 then 169 else q

private def smallSet : Finset ℕ := {2,3,5,7,11,13,17,19,23}

private def tailFloor (q : ℕ) := if 23 < q then q else 0

private theorem tail_sum {s : Finset ℕ} (pr : ∀ q ∈ s, q.Prime) (big : ∀ q ∈ s, 23 < q) :
    mass 2 s floor13 < 114830976905/13374150672384 := by
  have floor (q : ℕ) (h : q ∈ s) : floor13 q = q := by
    have := big q h
    simp [floor13,show q ≠ 2 by omega,
    show q ≠ 3 by omega,show q ≠ 5 by omega,show q ≠ 13 by omega]
  have ub := mass_certificate (s:=s) (y:=floor13) (low:=tailFloor) (e:=2) (D:=1000000000)
    (by decide : 2 ≤ 6803) (by decide) (by decide) pr (fun q h => (floor q h).ge)
    (fun q h _ => by simpa [tailFloor,big q h,floor q h] using (pr q h).pos)
  rw [show capPrefix 1000000000 2 tailFloor 6803 = 8413934 by decide] at ub
  exact ub.trans_lt (by norm_num)

/-- The reverse prime 13 must have shorter exponent zero. -/
theorem five_new_thirteen {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) : 13 ∈ rising m n ∧ n.factorization 13 = 0 := by
  have dec := (five_reverse_two_thirteen hn hm H hit).2
  refine ⟨dec,?_⟩
  by_contra old
  let s := changed n m
  let a := s.filter (· ≤ 23)
  let b := s \ a
  let V := fun q => powerCap 2 (floor13 q)
  have low (q : ℕ) (h : q ∈ s) : 1 < floor13 q ∧ floor13 q ≤ firstPower n m q := by
    unfold floor13
    split_ifs with eq eq eq eq
    · subst q; exact ⟨by decide,(five_four_changes hn hm H hit (Or.inl rfl)).2.ge⟩
    · subst q; exact ⟨by decide,(five_four_changes hn hm H hit (Or.inr (Or.inl rfl))).2.ge⟩
    · subst q; exact ⟨by decide,(exceptional_first H).ge⟩
    · subst q
      rw [←first_swap n m,first_on dec]
      exact ⟨by decide,Nat.pow_le_pow_right (by decide : 0 < 13)
          (by omega : 2 ≤ n.factorization 13+1)⟩
    · exact ⟨(changed_prime h).one_lt,first_base ..⟩
  have sub : a ⊆ s := filter_subset ..
  have hs : a ⊆ smallSet := by
    have cert : ∀ q ∈ range 24, q.Prime → q ∈ smallSet := by decide
    intro q h
    obtain ⟨mem,le⟩ := mem_filter.mp h
    exact cert q (mem_range.mpr (by omega)) (changed_prime mem)
  have headbound : (∏ q ∈ a, V q) ≤ 78457512991/73383542784 := by
    have all : ∀ q ∈ smallSet, 1 < floor13 q := by decide
    apply le_trans (prod_le_prod_of_subset_of_one_le₀ hs
      (fun q h => zero_le_one.trans (cap_one (by decide : 0 < 2) (all q (hs h))))
      (fun q h _ => cap_one (by decide : 0 < 2) (all q h)))
    norm_num [smallSet,powerCap,floor13,prod_insert,prod_singleton]
  have prB (q : ℕ) (h : q ∈ b) := changed_prime (mem_sdiff.mp h).1
  have high (q : ℕ) (h : q ∈ b) : 23 < q := by
    obtain ⟨mem,no⟩ := mem_sdiff.mp h
    exact lt_of_not_ge (fun le => no (mem_filter.mpr ⟨mem,le⟩))
  have tail := prod_loss b V (fun q h => cap_one (by decide : 0 < 2) (low q (mem_sdiff.mp h).1).1)
  simp only [V,powerCap,inv_inv,sub_sub_cancel] at tail
  have lt := tail.trans_lt (tail_sum prB high)
  have bp : 0 < ∏ q ∈ b, V q := prod_pos
      (fun q h => zero_lt_one.trans_le (cap_one (by decide : 0 < 2) (low q (mem_sdiff.mp h).1).1))
  change 1-(∏ q ∈ b, V q)⁻¹ < _ at lt
  have tot := both_product_cap (by decide : 0 < 2)
      ((collision_iff_sides hn hm (by decide : 2 ≤ 2)).mp hit) low
  rw [(five_square_ratio hn hm H hit).1] at tot
  change (27/26:ℚ)^2 ≤ ∏ q ∈ s, V q at tot
  rw [←prod_sdiff sub] at tot
  have cmp := tot.trans (mul_le_mul_of_nonneg_left headbound bp.le)
  change (27/26:ℚ)^2 ≤ (∏ q ∈ b, V q)*(78457512991/73383542784) at cmp
  have ii : (78457512991/73383542784:ℚ)/(27/26)^2 < (∏ q ∈ b, V q)⁻¹ := by linarith only [lt]
  rw [←one_div,div_lt_div_iff₀ (by norm_num) bp] at ii
  linarith only [ii,cmp]

end DivisorPilot.EulerRatio

-- FiveSquarePartition
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

theorem subset_first_product {k a b : ℕ} {s : Finset ℕ} (hk : 0 < k) (sub : s ⊆ rising a b)
    (alignedS : ∀ q ∈ s, b.factorization q+1 ∣ a.factorization q+1) :
    (∏ q ∈ s, (1+1/(firstPower a b q:ℚ)^k)) ≤ side k a b := by
  let J := fun q => jump (q^k) (b.factorization q) (a.factorization q)
  have ge (q : ℕ) (h : q ∈ rising a b) : 1 ≤ J q :=
    (jump_one_lt (one_lt_pow₀ (rising_prime h).one_lt hk.ne') (mem_rising.mp h)).le
  exact (prod_le_prod₀ (fun _ _ => by positivity)
    (fun q h => first_aligned_jump hk (sub h) (alignedS q h))).trans
    (prod_le_prod_of_subset_of_one_le₀ sub
        (fun q h => zero_le_one.trans (ge q (sub h))) (fun q h _ => ge q h))

theorem five_square_partition {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) : 7 ∈ rising n m ∧ 2 ∈ rising m n ∧ 13 ∈ rising m n ∧
      ((3 ∈ rising n m ∧ 11 ∈ rising m n) ∨ (11 ∈ rising n m ∧ 3 ∈ rising m n)) := by
  have eq := (collision_iff_sides hn hm (by decide : 2 ≤ 2)).mp hit
  have x := (five_square_ratio hn hm H hit).1
  have d2 := (five_reverse_two_thirteen hn hm H hit).1
  obtain ⟨d13,new13⟩ := five_new_thirteen hn hm H hit
  have v13 : firstPower n m 13 = 13 := by rw [←first_swap n m,first_on d13,new13]; decide
  obtain ⟨_,v2⟩ := five_four_changes hn hm H hit (t:=2) (by decide)
  obtain ⟨m3,v3⟩ := five_four_changes hn hm H hit (t:=3) (by decide)
  obtain ⟨m7,v7⟩ := five_four_changes hn hm H hit (t:=7) (by decide)
  obtain ⟨m11,v11⟩ := five_four_changes hn hm H hit (t:=11) (by decide)
  norm_num at v2 v3 v7 v11
  have exclude (s : Finset ℕ) (no5 : 5 ∉ s)
      (big : 27/26 < ∏ q ∈ s, (1+1/(firstPower n m q:ℚ)^2)) :
      ¬ s ⊆ rising n m ∧ ¬ s ⊆ rising m n := by
    constructor
    · intro sub
      have hi := subset_first_product (by decide : 0 < 2) sub
          (fun q h => H.other q (sub h) (fun e => no5 (e ▸ h)))
      rw [eq,x] at hi
      exact big.not_ge hi
    · intro sub
      have hi := subset_first_product (by decide : 0 < 2) sub (fun q h => H.reverse q (sub h))
      rw [first_swap n m,x] at hi
      exact big.not_ge hi
  have s7 := (exclude {2,7,13} (by decide) (by norm_num [prod_insert,v2,v7,v13])).2
  have pos7 : 7 ∈ rising n m := (mem_union.mp m7).resolve_right (fun h =>
    s7 (by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨d2,h,d13⟩))
  have pos := (exclude {3,7,11} (by decide) (by norm_num [prod_insert,v3,v7,v11])).1
  have neg := (exclude {2,3,11,13} (by decide) (by norm_num [prod_insert,v2,v3,v11,v13])).2
  refine ⟨pos7,d2,d13,?_⟩
  rcases mem_union.mp m3 with h|h
  · exact Or.inl ⟨h,(mem_union.mp m11).resolve_left (fun i =>
      pos (by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨h,pos7,i⟩))⟩
  · exact Or.inr ⟨(mem_union.mp m11).resolve_right (fun i =>
      neg (by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨d2,h,i,d13⟩)),h⟩

end DivisorPilot.EulerRatio

-- Residual287
namespace DivisorPilot.Square27
open ArithmeticFunction Finset TwoAdic Separation

theorem geom_pos287 (x e : ℕ) : 0 < geom x (2*e+1) := by
  unfold geom
  rw [sum_range_succ']
  simp

/-- For a base congruent to one modulo an odd prime, LTE gives the
valuation of the length for any nonempty geometric sum. -/
theorem geom_val_at_one {l x L : ℕ} (hl : l.Prime) (hl2 : 2 < l) (hx : 1 < x)
    (hL : 0 < L) (hd : l ∣ x-1) : padicValNat l (geom x L) = padicValNat l L := by
  let _ : Fact l.Prime := ⟨hl⟩
  have hcop : ¬l ∣ x := by
    intro hdx
    have dd : l ∣ x-(x-1) := Nat.dvd_sub hdx hd
    rw [show x-(x-1) = 1 by omega] at dd
    exact hl.not_dvd_one dd
  have z := padicValNat.pow_sub_pow (p:=l) (hl.odd_of_ne_two hl2.ne') hx hd hcop (n:=L) hL.ne'
  simp only [one_pow] at z
  have gp : 0 < geom x L := by
    have m := single_le_sum (f:=fun i => x^i)
        (fun i (_ : i ∈ range L) => Nat.zero_le _) (mem_range.mpr hL)
    exact (by decide : 0 < 1).trans_le (by simpa only [geom,pow_zero] using m)
  have product : geom x L*(x-1) = x^L-1 := geom_sum_mul_of_one_le hx.le L
  rw [←product,padicValNat.mul gp.ne' (Nat.sub_pos_of_lt hx).ne'] at z
  omega

theorem other_prime {l G N : ℕ} (hl : l.Prime) (hG : 0 < G) (hv : padicValNat l G = 1)
    (hN : l < N) (hd : N ∣ G) : ∃ q, q.Prime ∧ q ∣ N ∧ q ≠ l := by
  by_cases hdiv : l ∣ N
  · obtain ⟨s,hs⟩ := hdiv
    have hs₁ : 1 < s := by
      by_contra! hsmall
      exact hN.not_ge (hs ▸ (Nat.mul_le_mul_left l hsmall).trans_eq (Nat.mul_one l))
    refine ⟨s.minFac,Nat.minFac_prime hs₁.ne', (Nat.minFac_dvd s).trans (hs ▸ dvd_mul_left _ _),?_⟩
    intro he
    have dd := Nat.minFac_dvd s
    rw [he] at dd
    have dz : l^2 ∣ G := by
      rw [pow_two]
      exact (hs ▸ (Nat.mul_dvd_mul_left l dd) : l*l ∣ N).trans hd
    have z := (Nat.pow_dvd_iff_le_padicValNat hl.ne_one hG.ne').mp dz
    omega
  · exact ⟨N.minFac,Nat.minFac_prime (hl.one_lt.trans hN).ne',Nat.minFac_dvd N,
      fun he => hdiv (he ▸ Nat.minFac_dvd N)⟩

private theorem geom_spec287 (a n : ℕ) (ha : 1 ≤ a) : geom a n*(a-1)+1 = a^n := by
  simpa only [Nat.sub_add_cancel ha,geom] using geom_sum_mul_add (a-1) n

/-- The two odd-length cyclotomic factors. The gap identity implies that any
common prime divisor divides 2. Keeping the length symbolic avoids polynomial expansion. -/
theorem split_geom_odd_signed {p m l : ℕ} (hm : 0 < m) (hL : l = 2*m+1) (hbig : l < p) :
    ∃ A B, A*B = geom (p^2) l ∧ A*(p-1)+2 = B*(p+1) ∧ l < A ∧ l < B ∧
      A*(p-1)+1 = p^l ∧ B*(p+1) = p^l+1 := by
  have hp : 1 < p := by omega
  let A := geom p l
  let S := geom (p^2) m
  let B := 1+(p-1)*p*S
  have pos : 0 < (p-1)*(p+1) := Nat.mul_pos (by omega) (by omega)
  have diff : p^2-1 = (p-1)*(p+1) := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [hv,Nat.succ_eq_add_one,Nat.add_sub_cancel]
    have a : (v+1)^2 = v*(v+1+1)+1 := by ring
    omega
  have sa : A*(p-1)+1 = p^l := geom_spec287 p l hp.le
  have ss : S*((p-1)*(p+1))+1 = (p^2)^m := diff ▸ geom_spec287 (p^2) m (one_le_pow₀ hp.le)
  have sb : B*(p+1) = p^l+1 := calc
    _ = p*(S*((p-1)*(p+1))+1)+1 := by dsimp only [B]; ring
    _ = _ := by rw [ss,hL,pow_succ p (2*m),← pow_mul]; ring
  have sg := geom_spec287 (p^2) l (one_le_pow₀ hp.le)
  rw [diff,← pow_mul, Nat.mul_comm 2 l,pow_mul,←sa] at sg
  refine ⟨A,B,?_,by omega,?_,?_,sa,sb⟩
  · apply Nat.eq_of_mul_eq_mul_right pos
    calc
      _ = (A*(p-1))*(B*(p+1)) := by ring
      _ = _ := by rw [sb,← sa]; nlinarith only [sg]
  · have i1 : 1 ∈ range l := mem_range.mpr (by omega)
    have s := single_le_sum (f:=fun i => p^i) (fun i (_ : i ∈ range l) => Nat.zero_le _) i1
    change l < ∑ i ∈ range l, p^i
    exact hbig.trans_le (by simpa only [pow_one] using s)
  · have i0 : 0 ∈ range m := mem_range.mpr hm
    have s := single_le_sum (f:=fun i => (p^2)^i) (fun i (_ : i ∈ range m) => Nat.zero_le _) i0
    change 1 ≤ S at s
    have pp : p ≤ (p-1)*p := by simpa using Nat.mul_le_mul_right p (show 1 ≤ p-1 by omega)
    have sbig := (Nat.mul_le_mul_left ((p-1)*p) s)
    dsimp only [B]
    omega

theorem split_geom_odd {p m l : ℕ} (hm : 0 < m) (hL : l = 2*m+1) (hbig : l < p) :
    ∃ A B, A*B = geom (p^2) l ∧ A*(p-1)+2 = B*(p+1) ∧ l < A ∧ l < B := by
  obtain ⟨A,B,prod,gap,ha,hb,_,_⟩ := split_geom_odd_signed hm hL hbig
  exact ⟨A,B,prod,gap,ha,hb⟩

end DivisorPilot.Square27

-- BlockBalance
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

private theorem block_pos {k n m q h : ℕ} (len : n.factorization q+1 = (m.factorization q+1)*h) :
    0 < alignedBlock k n m q := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (length_pos len).ne'
  rw [block_eq len,hi]
  exact geom_succ_pos ..

theorem powers_value (t n m k : ℕ) :
    (powers k n m).factorization t = k*(n.factorization t-m.factorization t) := by
  unfold powers
  rw [Nat.factorization_prod_apply
      (fun q h => pow_ne_zero _ (pow_ne_zero _ (rising_prime h).ne_zero))]
  have atq (q : ℕ) (h : q ∈ rising n m) :
      (((q^k)^(n.factorization q-m.factorization q)).factorization t) =
        if q = t then k*(n.factorization q-m.factorization q) else 0 := by
    rw [←pow_mul,(rising_prime h).factorization_pow,Finsupp.single_apply]
  rw [sum_congr rfl atq]
  by_cases mem : t ∈ rising n m
  · simp [mem]
  · have le := not_lt.mp (fun h => mem (mem_rising.mpr h))
    simp [mem,Nat.sub_eq_zero_of_le le]

/-- The two separate natural-number accounts for the same grid numerator.
Every relevant prime, including an outside prime, uses the very same j. -/
theorem grid_value_rows {n m k p : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 2 ≤ k)
    (H : OneException p n m) (hit : F k n = F k m) :
    ∃ j : ℕ, 0 < j ∧ side k m n = 1+(j:ℚ)/((p:ℚ)^k+1) ∧ ∀ t : ℕ,
      ((geom (p^k) (n.factorization p+1)).factorization t +
        ∑ q ∈ (rising n m).erase p, (alignedBlock k n m q).factorization t =
            (p^k+1+j).factorization t+k*(n.factorization t-m.factorization t)) ∧
      ((p^k+1).factorization t + ∑ q ∈ rising m n, (alignedBlock k m n q).factorization t =
          (p^k+1+j).factorization t+k*(m.factorization t-n.factorization t)) := by
  obtain ⟨j,jpos,x,plus,minus⟩ := collision_grid hn hm hk H hit
  have blockP (q : ℕ) (mem : q ∈ (rising n m).erase p) : alignedBlock k n m q ≠ 0 := by
    obtain ⟨ne,inc⟩ := mem_erase.mp mem
    obtain ⟨h,len⟩ := H.other q inc ne
    exact (block_pos len).ne'
  have blockM (q : ℕ) (mem : q ∈ rising m n) : alignedBlock k m n q ≠ 0 := by
    obtain ⟨h,len⟩ := H.reverse q mem
    exact (block_pos len).ne'
  refine ⟨j,jpos,x,fun t => ?_⟩
  have a := congrArg (fun z : ℕ => z.factorization t) plus
  have b := congrArg (fun z : ℕ => z.factorization t) minus
  change (_*_ : ℕ).factorization t = (_*_ : ℕ).factorization t at a b
  rw [otherBlocks,Nat.factorization_mul (geom_succ_pos ..).ne'
      (prod_ne_zero_iff.mpr blockP),Finsupp.add_apply,
    Nat.factorization_prod_apply blockP,Nat.factorization_mul (by omega) (powers_pos ..).ne',
    Finsupp.add_apply,powers_value] at a
  rw [alignedProduct,Nat.factorization_mul (Nat.succ_ne_zero (p^k))
      (prod_ne_zero_iff.mpr blockM),Finsupp.add_apply,
    Nat.factorization_prod_apply blockM,Nat.factorization_mul (by omega) (powers_pos ..).ne',
    Finsupp.add_apply,powers_value] at b
  exact ⟨a,b⟩

private theorem geom_nonempty {x h : ℕ} (pos : 0 < h) : 0 < geom x h := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact geom_succ_pos ..

/-- The entire receipt at an odd prime is the first full-period valuation
plus the valuation of the number of periods. A nonmultiple of the order pays zero.
The statement includes bases divisible by t and multiples of arbitrary length. -/
theorem block_period_value {x t h : ℕ} (pr : t.Prime) (odd : 2 < t) (big : 1 < x) (pos : 0 < h) :
    let d := orderOf (x:ZMod t)
    (geom x h).factorization t = if d ∣ h then
        (geom x d).factorization t + (h/d).factorization t else 0 := by
  intro d
  split_ifs with dv
  · have dpos : 0 < d := Nat.pos_of_dvd_of_pos dv pos
    have full : (x:ZMod t)^d = 1 := pow_orderOf_eq_one _
    have xb : 1 < x^d := one_lt_pow₀ big dpos.ne'
    have congr : t ∣ x^d-1 := (ZMod.natCast_eq_zero_iff _ t).mp (by
      rw [Nat.cast_sub xb.le,Nat.cast_pow,Nat.cast_one,full,sub_self])
    obtain ⟨z,len⟩ := dv
    have zpos : 0 < z := by
      rw [len] at pos
      exact Nat.pos_of_ne_zero (fun e => by simp [e] at pos)
    rw [len,Nat.mul_div_cancel_left _ dpos,geom_chunks,
      Nat.factorization_mul (geom_nonempty dpos).ne' (geom_nonempty zpos).ne',Finsupp.add_apply]
    congr 1
    simpa only [Nat.factorization_def _ pr] using Square27.geom_val_at_one pr odd xb zpos congr
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro paid
    have zero := (ZMod.natCast_eq_zero_iff _ t).mpr paid
    simp only [geom,Nat.cast_sum,Nat.cast_pow] at zero
    have eq := geom_sum_mul (x:ZMod t) h
    rw [zero,zero_mul] at eq
    exact dv (orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp eq.symm))

end DivisorPilot.EulerRatio

-- FiveSquareAccounts
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

def lengthMultiple (n m q : ℕ) := (n.factorization q+1)/(m.factorization q+1)

private theorem odd_mod_two {a : ℕ} (odd : Odd a) : (a:ZMod 2) = 1 := by
  obtain ⟨z,hz⟩ := odd
  rw [hz,Nat.cast_add,Nat.cast_mul,Nat.cast_one,show ((2:ℕ):ZMod 2) = 0 by decide,zero_mul,zero_add]

/-- A square of an odd integer is 1 modulo 4. Each factor of two in
a nonempty geometric sum comes exactly from its length. -/
theorem odd_square_two_value {a h : ℕ} (big : 1 < a) (odd : Odd a) (pos : 0 < h) :
    (geom (a^2) h).factorization 2 = h.factorization 2 := by
  have unit := odd_mod_two odd
  have modtwo : 2 ∣ geom (a^2) h ↔ 2 ∣ h := by
    rw [← ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff]
    simp [geom,unit]
  by_cases hd : 2 ∣ h
  · have a2 := one_lt_pow₀ big (by decide : 2 ≠ 0)
    have one : padicValNat 2 (a^2+1) = 1 := by
      obtain ⟨z,rfl⟩ := odd
      rw [show (2*z+1)^2+1 = 2*(2*(z^2+z)+1) by ring,
        padicValNat.mul (by decide) (by positivity),padicValNat_self,
        padicValNat.eq_zero_of_not_dvd (show ¬2 ∣ 2*(z^2+z)+1 by omega)]
    have nz : ¬2 ∣ a^2 := by
      have u := odd.pow (n:=2)
      obtain ⟨i,hi⟩ := u
      omega
    have lte := padicValNat.pow_two_sub_one a2 nz pos.ne' (even_iff_two_dvd.mpr hd)
    have gp : 0 < geom (a^2) h := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      exact geom_succ_pos ..
    rw [←show geom (a^2) h*(a^2-1) = (a^2)^h-1 from geom_sum_mul_of_one_le a2.le h,
      padicValNat.mul gp.ne' (Nat.sub_pos_of_lt a2).ne',one] at lte
    simp only [Nat.factorization_def _ Nat.prime_two]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd (fun dv => hd (modtwo.mp dv)),
      Nat.factorization_eq_zero_of_not_dvd hd]

private theorem no_five_in_reverse {n m q : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (mem : q ∈ rising m n) : ¬5 ∣ alignedBlock 2 m n q := by
  intro dv
  have pay := (five_square_ratio hn hm H hit).2.2
  have db : 5 ∣ alignedProduct 2 m n := dv.trans (dvd_prod_of_mem _ mem)
  have dl : 5 ∣ 26*alignedProduct 2 m n := dvd_mul_of_dvd_right db _
  rw [pay] at dl
  have bad := prime_in_powers (by decide : Nat.Prime 5)
      (((by decide : Nat.Prime 5).dvd_mul.mp dl).resolve_left (by decide))
  exact (mem_rising.mp H.rises).not_ge (mem_rising.mp bad).le

/-- If the increasing grid numerator is odd and 2 does not increase, every
ordinary increasing multiplier is odd. The exponent k and the exceptional
prime are arbitrary. -/
theorem odd_grid_lengths {n m p q k v : ℕ} (H : OneException p n m) (mem : q ∈ (rising n m).erase p)
    (no2 : 2 ∉ rising n m) (oddv : ¬2 ∣ v)
    (pay : exceptionNumerator k p n m = v*powers k n m) : ¬2 ∣ lengthMultiple n m q := by
  obtain ⟨ne,inc⟩ := mem_erase.mp mem
  have qodd := (rising_prime inc).odd_of_ne_two (fun e => no2 (e ▸ inc))
  obtain ⟨h,len⟩ := H.other q inc ne
  intro even
  rw [lengthMultiple,len,Nat.mul_div_cancel_left _ (by omega)] at even
  have db : 2 ∣ alignedBlock k n m q := by
    rw [block_eq len,←ZMod.natCast_eq_zero_iff]
    have zero := (ZMod.natCast_eq_zero_iff _ 2).mpr even
    simpa [geom,odd_mod_two qodd] using zero
  have dv : 2 ∣ otherBlocks k p n m := db.trans (dvd_prod_of_mem _ mem)
  have dl : 2 ∣ exceptionNumerator k p n m := dvd_mul_of_dvd_right dv _
  rw [pay] at dl
  exact no2 (prime_in_powers Nat.prime_two ((Nat.prime_two.dvd_mul.mp dl).resolve_left oddv))

theorem five_positive_odd {n m q : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (mem : q ∈ (rising n m).erase 5) : ¬2 ∣ lengthMultiple n m q := by
  have dec := (five_reverse_two_thirteen hn hm H hit).1
  exact odd_grid_lengths H mem (fun h => (mem_rising.mp h).not_ge (mem_rising.mp dec).le)
    (by decide : ¬2 ∣ 27) (five_square_ratio hn hm H hit).2.1

/-- At 2 the shorter length is 3 and its multiplier must be odd and at
least 3. All odd reverse blocks together must furnish at least eleven
factors of 2, with an exact equation for their total. -/
theorem five_reverse_two_cost {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) :
    n.factorization 2 = 2 ∧ ¬2 ∣ lengthMultiple m n 2 ∧
    let S := ∑ q ∈ (rising m n).erase 2, (lengthMultiple m n q).factorization 2
    1+S = 2*(m.factorization 2-n.factorization 2) ∧ 11 ≤ S := by
  have dec := (five_reverse_two_thirteen hn hm H hit).1
  have fp := (five_four_changes hn hm H hit (t:=2) (by decide)).2
  rw [←first_swap n m,first_on dec] at fp
  have ep := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (show 2^(n.factorization 2+1) = 2^3 from fp)
  have shorter : n.factorization 2 = 2 := by omega
  obtain ⟨h,len⟩ := H.reverse 2 dec
  have hm2 : lengthMultiple m n 2 = h := by
    rw [lengthMultiple,len,Nat.mul_div_cancel_left _ (by omega)]
  have odd : ¬2 ∣ h := by
    rintro ⟨v,hv⟩
    apply no_five_in_reverse hn hm H hit dec
    rw [block_eq len,shorter,hv,geom_chunks]
    exact dvd_mul_of_dvd_left (by decide) _
  have diff := mem_rising.mp dec
  have cover : 6 ≤ m.factorization 2-n.factorization 2 := by rw [shorter] at len diff ⊢; omega
  obtain ⟨j,_,x,rows⟩ := grid_value_rows hn hm (by decide : 2 ≤ 2) H hit
  rw [(five_square_ratio hn hm H hit).1] at x
  norm_num at x
  have j1 : j = 1 := by exact_mod_cast (show (j:ℚ) = 1 by linarith)
  have row := (rows 2).2
  subst j
  change (26:ℕ).factorization 2 + _ = (27:ℕ).factorization 2 + _ at row
  have v26 : (26:ℕ).factorization 2 = 1 := by
    have dvd := Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (26:ℕ) ≠ 0) (k:=2)
    have pos := Nat.prime_two.factorization_pos_of_dvd (by decide : (26:ℕ) ≠ 0) (by decide)
    have no := mt dvd.mpr (by decide : ¬2^2 ∣ 26)
    omega
  rw [v26,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 27),zero_add,
    ←add_sum_erase (rising m n) _ dec] at row
  have self : (alignedBlock 2 m n 2).factorization 2 = 0 := by
    have cop := (block_coprime (k:=2) len).coprime_dvd_left (by decide : 2 ∣ 2^2)
    exact Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp cop)
  rw [self,zero_add] at row
  have sumEq : (∑ q ∈ (rising m n).erase 2, (alignedBlock 2 m n q).factorization 2) =
      ∑ q ∈ (rising m n).erase 2, (lengthMultiple m n q).factorization 2 := by
    apply sum_congr rfl
    intro q g
    obtain ⟨ne,inc⟩ := mem_erase.mp g
    obtain ⟨r,lr⟩ := H.reverse q inc
    have pr := rising_prime inc
    rw [block_eq lr,lengthMultiple,lr,Nat.mul_div_cancel_left _ (by omega)]
    rw [show (q^2)^(n.factorization q+1) =
        (q^(n.factorization q+1))^2 by rw [←pow_mul,←pow_mul,Nat.mul_comm]]
    exact odd_square_two_value (one_lt_pow₀ pr.one_lt (by omega))
        ((pr.odd_of_ne_two ne).pow) (length_pos lr)
  rw [sumEq] at row
  exact ⟨shorter,hm2 ▸ odd,row,by omega⟩

end DivisorPilot.EulerRatio

-- BlockBalanceOrderPair
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation
set_option maxRecDepth 8192

private theorem prime_period_order {t r x : ℕ} (tp : t.Prime) (rp : r.Prime) (ne : r ≠ t)
    (dv : r ∣ geom x t) : orderOf (x:ZMod r) = t ∧ t ∣ r-1 ∧ ¬r ∣ x := by
  let _ : Fact r.Prime := ⟨rp⟩
  have z := (ZMod.natCast_eq_zero_iff _ r).mpr dv
  simp only [geom,Nat.cast_sum,Nat.cast_pow] at z
  have eq := geom_sum_mul (x:ZMod r) t
  rw [z,zero_mul] at eq
  have full := sub_eq_zero.mp eq.symm
  have nz : (x:ZMod r) ≠ 0 := by intro e; rw [e,zero_pow tp.ne_zero] at full; exact zero_ne_one full
  have ord : orderOf (x:ZMod r) = t := by
    apply ((Nat.dvd_prime tp).mp (orderOf_dvd_of_pow_eq_one full)).resolve_left
    intro trivial
    rw [orderOf_eq_one_iff.mp trivial] at z
    have divides : r ∣ t := (ZMod.natCast_eq_zero_iff _ r).mp (by simpa using z)
    exact ne (((Nat.dvd_prime tp).mp divides).resolve_left rp.ne_one)
  exact ⟨ord,ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz),
    fun d => nz ((ZMod.natCast_eq_zero_iff _ r).mpr d)⟩

/-- Square-factor splitting is arithmetic in the base. It has no hypothesis
about the original inputs apart from the divisibility on this single side. -/
theorem square_period_two_bases {t y h Q k n m : ℕ} (tp : t.Prime) (t2 : 2 < t) (big : t < y)
    (unit : t ∣ y^2-1) (hd : t ∣ h) (pay : geom (y^2) h ∣ Q*powers k n m)
    (coeff : ∀ r, r.Prime → t ∣ r-1 → ¬r ∣ Q) :
    ∃ r s, r ≠ s ∧ (r ∈ rising n m ∧ t ∣ r-1 ∧ orderOf ((y^2:ℕ):ZMod r) = t ∧ ¬r ∣ y) ∧
      (s ∈ rising n m ∧ t ∣ s-1 ∧ orderOf ((y^2:ℕ):ZMod s) = t ∧ ¬s ∣ y) := by
  let _ : Fact t.Prime := ⟨tp⟩
  obtain ⟨i,ti⟩ := tp.odd_of_ne_two t2.ne'
  have pos : 0 < geom (y^2) t := by rw [ti]; exact Square27.geom_pos287 ..
  have val : padicValNat t (geom (y^2) t) = 1 :=
    (Square27.geom_val_at_one tp t2
        (one_lt_pow₀ (by omega : 1 < y) (by decide)) tp.pos unit).trans padicValNat_self
  obtain ⟨A,B,prod,gap,ha,hb⟩ := Square27.split_geom_odd (by omega : 0 < i) ti big
  have da : A ∣ geom (y^2) t := prod ▸ dvd_mul_right _ _
  have db : B ∣ geom (y^2) t := prod ▸ dvd_mul_left _ _
  obtain ⟨r,rp,ra,rn⟩ := Square27.other_prime tp pos val ha da
  obtain ⟨s,sp,sb,sn⟩ := Square27.other_prime tp pos val hb db
  have into : geom (y^2) t ∣ Q*powers k n m := by
    obtain ⟨v,hv⟩ := hd
    rw [hv,geom_chunks] at pay
    exact (dvd_mul_right _ _).trans pay
  have force (q : ℕ) (pr : q.Prime) (ne : q ≠ t) (dv : q ∣ geom (y^2) t) :
      q ∈ rising n m ∧ t ∣ q-1 ∧ orderOf ((y^2:ℕ):ZMod q) = t ∧ ¬q ∣ y := by
    obtain ⟨ord,cong,notbase⟩ := prime_period_order tp pr ne dv
    exact ⟨prime_in_powers pr ((pr.dvd_mul.mp (dv.trans into)).resolve_left (coeff q pr cong)),
      cong,ord,fun z => notbase (z.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))⟩
  have rr := force r rp rn (ra.trans da)
  refine ⟨r,s,?_,rr,force s sp sn (sb.trans db)⟩
  rintro rfl
  have d : r ∣ A*(y-1)+2 := by rw [gap]; exact dvd_mul_of_dvd_left sb _
  have d2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left ra (y-1))).mp d
  have r2 := ((Nat.dvd_prime Nat.prime_two).mp d2).resolve_left rp.ne_one
  have cong := rr.2.1
  rw [r2] at cong
  exact tp.not_dvd_one cong

end DivisorPilot.EulerRatio

-- FiveFreshWindow
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

theorem finite_square_prime_cap (s : Finset ℕ) (pr : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, powerCap 2 p) < 164494/100000 := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (1:ℝ)/(n:ℝ)^2
    map_one' := by norm_num
    map_mul' := by intro a b; simp [mul_pow, mul_comm] }
  have sum : Summable f := hasSum_zeta_two.summable
  have filter : s.filter Nat.Prime = s := filter_eq_self.mpr pr
  have eqn := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers sum s
  rw [filter] at eqn
  have bound := Summable.tsum_subtype_le (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) (Nat.factoredNumbers s)
    (fun _ => by positivity) hasSum_zeta_two.summable
  rw [hasSum_zeta_two.tsum_eq] at bound
  have realbound : (∏ p ∈ s, ((1:ℝ)-1/(p:ℝ)^2)⁻¹) ≤ Real.pi^2/6 := eqn.le.trans bound
  have pi2 := mul_self_lt_mul_self Real.pi_pos.le Real.pi_lt_d6
  have scale : Real.pi^2/6 < (164494:ℝ)/100000 := by nlinarith only [pi2]
  have result := realbound.trans_lt scale
  unfold powerCap
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact result

theorem cap_formula {q : ℕ} (hq : 1 < q) :
    powerCap 2 q = 1 + 1 / ((q:ℚ)^2-1) := by
  have pos : (1:ℚ) < (q:ℚ)^2 := one_lt_pow₀ (by exact_mod_cast hq) (by decide)
  unfold powerCap
  field_simp [show (q:ℚ)^2-1 ≠ 0 by linarith]
  ring

theorem cap_ge_one {q : ℕ} (hq : 1 < q) : 1 ≤ powerCap 2 q := by
  rw [cap_formula hq]
  have pos : (1:ℚ) < (q:ℚ)^2 := one_lt_pow₀ (by exact_mod_cast hq) (by decide)
  linarith only [one_div_pos.mpr (sub_pos.mpr pos)]

theorem cap_antitone {q y : ℕ} (hq : 1 < q) (le : q ≤ y) :
    powerCap 2 y ≤ powerCap 2 q := by
  rw [cap_formula hq,cap_formula (hq.trans_le le)]
  have pos : (1:ℚ) < (q:ℚ)^2 := one_lt_pow₀ (by exact_mod_cast hq) (by decide)
  apply add_le_add_right
  apply one_div_le_one_div_of_le (sub_pos.mpr pos)
  gcongr

theorem side_square_cap (a b : ℕ) :
    side 2 a b ≤ ∏ q ∈ rising a b, powerCap 2 (firstPower a b q) := by
  apply prod_le_prod₀
  · exact fun q h => (zero_lt_one.trans (jump_one_lt
      (one_lt_pow₀ (rising_prime h).one_lt (by decide : 2 ≠ 0)) (mem_rising.mp h))).le
  · intro q h
    rw [cap_formula ((rising_prime h).one_lt.trans_le (first_base q a b))]
    have ub := jump_lt (one_lt_pow₀ (rising_prime h).one_lt (by decide : 2 ≠ 0))
        (mem_rising.mp h).le
    have fp : ((q^2:ℕ):ℚ)^(b.factorization q+1) = (firstPower a b q:ℚ)^2 := by
      simp only [first_on h,Nat.cast_pow,←pow_mul,Nat.mul_comm 2]
    rw [fp] at ub
    exact ub.le

/-- Upper bound obtained by replacing specified prime caps on a finite set
and using the full prime Euler product for all other primes. -/
theorem marked_square_cap {s M : Finset ℕ} {y : ℕ → ℕ} {v : ℕ → ℚ}
    (pr : ∀ q ∈ s, q.Prime) (pm : ∀ q ∈ M, q.Prime)
    (base : ∀ q ∈ s, q ≤ y q) (ones : ∀ q ∈ M, 1 ≤ v q)
    (mark : ∀ q ∈ s, q ∈ M → powerCap 2 (y q) ≤ v q) :
    (∏ q ∈ s, powerCap 2 (y q)) * (∏ q ∈ M, powerCap 2 q) <
      (164494/100000) * ∏ q ∈ M, v q := by
  let R := s ∪ M
  let V := fun q => if q ∈ M then v q else powerCap 2 q
  have prs (q : ℕ) (h : q ∈ R) : q.Prime := (mem_union.mp h).elim (pr q) (pm q)
  have vr (q : ℕ) (h : q ∈ R) : 1 ≤ V q := by
    dsimp [V]
    split_ifs with m
    · exact ones q m
    · exact cap_ge_one (prs q h).one_lt
  have step : (∏ q ∈ s, powerCap 2 (y q)) ≤ ∏ q ∈ R, V q := by
    apply le_trans (prod_le_prod₀ (g := V) (fun q h => zero_le_one.trans
      (cap_ge_one ((pr q h).one_lt.trans_le (base q h)))) ?_)
    · exact prod_le_prod_of_subset_of_one_le₀ subset_union_left
        (fun q h => zero_le_one.trans (vr q (mem_union_left _ h))) (fun q h _ => vr q h)
    · intro q h
      dsimp [V]
      split_ifs with mem
      · exact mark q h mem
      · exact cap_antitone (pr q h).one_lt (base q h)
  have outside : (∏ q ∈ R \ M, V q) = ∏ q ∈ R \ M, powerCap 2 q :=
    prod_congr rfl (fun q h => ite_eq_right (mem_sdiff.mp h).2)
  have inside : (∏ q ∈ M, V q) = ∏ q ∈ M, v q :=
    prod_congr rfl (fun q h => ite_eq_left h)
  have sub : M ⊆ R := subset_union_right
  have equiv : (∏ q ∈ R, V q) * (∏ q ∈ M, powerCap 2 q) =
      (∏ q ∈ R, powerCap 2 q) * (∏ q ∈ M, v q) := by
    rw [←prod_sdiff (f:=V) sub, ←prod_sdiff (f:=powerCap 2) sub, outside, inside]
    ring
  have mp : 0 ≤ ∏ q ∈ M, powerCap 2 q :=
    prod_nonneg (fun q h => zero_le_one.trans (cap_ge_one (pm q h).one_lt))
  have vp : 0 < ∏ q ∈ M, v q := prod_pos (fun q h => zero_lt_one.trans_le (ones q h))
  exact (mul_le_mul_of_nonneg_right step mp).trans_lt
    (equiv.trans_lt (mul_lt_mul_of_pos_right (finite_square_prime_cap R prs) vp))

private def smallFloor (q : ℕ) :=
  if q = 2 then 8 else if q = 3 then 9 else if q = 5 then 25 else q

private def windowWeight (A : Finset ℕ) (q : ℕ) : ℚ :=
  if q ≤ 13 then
    if q ∈ A then powerCap 2 (smallFloor q) else 1
  else powerCap 2 (q^2)

private theorem smallFloor_spec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (q : ℕ) :
    smallFloor q ≤ firstPower n m q := by
  unfold smallFloor
  split_ifs with h h h
  · subst q; exact (five_four_changes hn hm H hit (Or.inl rfl)).2.ge
  · subst q; exact (five_four_changes hn hm H hit (Or.inr (Or.inl rfl))).2.ge
  · subst q; exact (exceptional_first H).ge
  · exact first_base ..

private theorem windowWeight_ge {q : ℕ} (pr : q.Prime) (A : Finset ℕ) :
    1 ≤ windowWeight A q := by
  unfold windowWeight
  split_ifs
  · apply cap_ge_one
    unfold smallFloor
    split_ifs <;> first | decide | exact pr.one_lt
  · rfl
  · exact cap_ge_one (one_lt_pow₀ pr.one_lt (by decide))

/-- A changing prime with shorter exponent zero in the interval (13,T]. -/
def FreshWindow (a b : ℕ) (s : Finset ℕ) (T : ℕ) : Prop :=
  ∃ q ∈ s, 13 < q ∧ q ≤ T ∧ firstPower a b q = q

private def budgetOK (A : Finset ℕ) (T d : ℕ) : Prop :=
  (164494/100000:ℚ) * (∏ q ∈ T.primesLE, windowWeight A q) ≤
    (27/26:ℚ)^d * (∏ q ∈ T.primesLE, powerCap 2 q)

private instance (A : Finset ℕ) (T d : ℕ) : Decidable (budgetOK A T d) :=
  inferInstanceAs (Decidable ((_ : ℚ) ≤ _))

private theorem window_of_budget {n m T d : ℕ} {s A : Finset ℕ}
    (pr : ∀ q ∈ s, q.Prime) (small : ∀ q ∈ s, q ≤ 13 → q ∈ A)
    (floor : ∀ q, smallFloor q ≤ firstPower n m q)
    (x : (27/26:ℚ)^d ≤ ∏ q ∈ s, powerCap 2 (firstPower n m q))
    (cert : budgetOK A T d) : FreshWindow n m s T := by
  by_contra bad
  have mark (q : ℕ) (h : q ∈ s) (ht : q ∈ T.primesLE) :
        powerCap 2 (firstPower n m q) ≤ windowWeight A q := by
    unfold windowWeight
    split_ifs with smallq allow
    · apply cap_antitone _ (floor q)
      unfold smallFloor
      split_ifs <;> first | decide | exact (pr q h).one_lt
    · exact (allow (small q h smallq)).elim
    · have ne : firstPower n m q ≠ q := fun e =>
        bad ⟨q,h,lt_of_not_ge smallq,(Nat.mem_primesLE.mp ht).1,e⟩
      apply cap_antitone (one_lt_pow₀ (pr q h).one_lt (by decide))
      exact first_next (e := 1) (pr q h) (by simpa using first_base q n m) (by simpa using ne)
  have bound := marked_square_cap pr (fun _ h => (Nat.mem_primesLE.mp h).2)
    (fun q _ => first_base q n m) (fun _ h => windowWeight_ge (Nat.mem_primesLE.mp h).2 A) mark
  have pos : 0 ≤ ∏ q ∈ T.primesLE, powerCap 2 q :=
    prod_nonneg (fun _ h => zero_le_one.trans (cap_ge_one (Nat.mem_primesLE.mp h).2.one_lt))
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right x pos) bound).not_ge cert

private theorem small_by_opposite {a b : ℕ} {A B : Finset ℕ}
    (cover : ∀ q ∈ range 14, q.Prime → q ∈ A ∨ q ∈ B) (opp : B ⊆ rising b a) :
    ∀ q ∈ rising a b, q ≤ 13 → q ∈ A := by
  intro q h le
  exact (cover q (mem_range.mpr (by omega)) (rising_prime h)).resolve_right
    (fun hb => (mem_rising.mp h).not_ge (mem_rising.mp (opp hb)).le)

private theorem ok_19 : budgetOK {2,3,5,7,11,13} 19 2 := by
  have ps : Nat.primesLE 19 = {2,3,5,7,11,13,17,19} := by decide
  norm_num [budgetOK,ps,prod_insert,prod_singleton,windowWeight,smallFloor,powerCap]

private theorem ok_61 : budgetOK {3,5,7} 61 1 := by
  have ps : Nat.primesLE 61 = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide
  norm_num [budgetOK,ps,prod_insert,prod_singleton,windowWeight,smallFloor,powerCap]

private theorem ok_29 : budgetOK {2,11,13} 29 1 := by
  have ps : Nat.primesLE 29 = {2,3,5,7,11,13,17,19,23,29} := by decide
  norm_num [budgetOK,ps,prod_insert,prod_singleton,windowWeight,smallFloor,powerCap]

private theorem ok_31 : budgetOK {5,7,11} 31 1 := by
  have ps : Nat.primesLE 31 = {2,3,5,7,11,13,17,19,23,29,31} := by decide
  norm_num [budgetOK,ps,prod_insert,prod_singleton,windowWeight,smallFloor,powerCap]

private theorem ok_53 : budgetOK {2,3,13} 53 1 := by
  have ps : Nat.primesLE 53 = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53} := by decide
  norm_num [budgetOK,ps,prod_insert,prod_singleton,windowWeight,smallFloor,powerCap]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- Both possible placements require a new prime on each side in the
indicated window, without any restriction on other primes or lengths.
The two sides together must include a new 17 or 19. -/
theorem five_fresh_windows {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) :
    (∃ q ∈ changed n m, (q = 17 ∨ q = 19) ∧ firstPower n m q = q) ∧
    ((11 ∈ rising n m ∧ 3 ∈ rising m n ∧ FreshWindow n m (rising n m) 31 ∧
        FreshWindow n m (rising m n) 53) ∨
     (3 ∈ rising n m ∧ 11 ∈ rising m n ∧ FreshWindow n m (rising n m) 61 ∧
        FreshWindow n m (rising m n) 29)) := by
  have eqn := (collision_iff_sides hn hm (by decide : 2 ≤ 2)).mp hit
  have x := (five_square_ratio hn hm H hit).1
  have floor := smallFloor_spec hn hm H hit
  have plus := side_square_cap n m
  have rev := side_square_cap m n
  rw [eqn,x] at plus
  rw [x,first_swap n m] at rev
  have both := both_product_cap (y := firstPower n m) (by decide : 0 < 2) eqn
    (fun q h => ⟨(changed_prime h).one_lt.trans_le (first_base ..),le_rfl⟩)
  rw [x] at both
  have primeSmall : ∀ q ∈ range 14, q.Prime → q ∈ ({2,3,5,7,11,13} : Finset ℕ) := by decide
  obtain ⟨q,hq,lq,uq,fq⟩ := window_of_budget (T := 19) (fun _ h => changed_prime h)
    (fun q h le => primeSmall q (mem_range.mpr (by omega)) (changed_prime h)) floor both ok_19
  have shortList : ∀ q ∈ range 20, 13 < q → q.Prime → q = 17 ∨ q = 19 := by decide
  refine ⟨⟨q,hq,shortList q (mem_range.mpr (by omega)) lq (changed_prime hq),fq⟩,?_⟩
  rw [←pow_one (27/26 : ℚ)] at plus rev
  obtain ⟨a7,b2,b13,layouts⟩ := five_square_partition hn hm H hit
  rcases layouts with ⟨a3,b11⟩ | ⟨a11,b3⟩
  · right
    have A : ({3,5,7} : Finset ℕ) ⊆ rising n m := by
      simpa only [insert_subset_iff,singleton_subset_iff] using And.intro a3 ⟨H.rises,a7⟩
    have B : ({2,11,13} : Finset ℕ) ⊆ rising m n := by
      simpa only [insert_subset_iff,singleton_subset_iff] using And.intro b2 ⟨b11,b13⟩
    exact ⟨a3,b11,window_of_budget (A := {3,5,7}) (fun _ h => rising_prime h)
      (small_by_opposite (by decide) B) floor plus ok_61,
      window_of_budget (A := {2,11,13}) (fun _ h => rising_prime h)
      (small_by_opposite (by decide) A) floor rev ok_29⟩
  · left
    have A : ({5,7,11} : Finset ℕ) ⊆ rising n m := by
      simpa only [insert_subset_iff,singleton_subset_iff] using And.intro H.rises ⟨a7,a11⟩
    have B : ({2,3,13} : Finset ℕ) ⊆ rising m n := by
      simpa only [insert_subset_iff,singleton_subset_iff] using And.intro b2 ⟨b3,b13⟩
    exact ⟨a11,b3,window_of_budget (A := {5,7,11}) (fun _ h => rising_prime h)
      (small_by_opposite (by decide) B) floor plus ok_31,
      window_of_budget (A := {2,3,13}) (fun _ h => rising_prime h)
      (small_by_opposite (by decide) A) floor rev ok_53⟩

theorem aligned_length_floor {a b q : ℕ} (h : q ∈ rising a b)
    (al : b.factorization q+1 ∣ a.factorization q+1) :
    2 ≤ lengthMultiple a b q ∧
      jump (q^2) (b.factorization q) (a.factorization q) =
          factor ((firstPower a b q)^2) (lengthMultiple a b q-1) := by
  obtain ⟨u,hu⟩ := al
  have inc := mem_rising.mp h
  rw [lengthMultiple,hu,Nat.mul_div_cancel_left _ (by omega)]
  constructor
  · by_contra! small; interval_cases u <;> simp_all
  · rw [aligned_ratio (pow_pos (rising_prime h).pos _) inc hu]
    simp only [first_on h,←pow_mul,Nat.mul_comm 2]

private theorem reverse_prime_of_block {n m q t : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (mem : q ∈ rising m n)
    (tp : t.Prime) (away : ¬t ∣ 27) (dvd : t ∣ alignedBlock 2 m n q) : t ∈ rising m n := by
  have all := dvd.trans (dvd_prod_of_mem (alignedBlock 2 m n) mem)
  have paid : t ∣ 26*alignedProduct 2 m n := dvd_mul_of_dvd_right all _
  rw [(five_square_ratio hn hm H hit).2.2] at paid
  exact prime_in_powers tp ((tp.dvd_mul.mp paid).resolve_left away)

theorem reverse_thirteen_odd {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) : ¬2 ∣ lengthMultiple m n 13 := by
  obtain ⟨b13,small⟩ := five_new_thirteen hn hm H hit
  rintro ⟨s,hs⟩
  have v : 5 ∣ alignedBlock 2 m n 13 := by
    change 5 ∣ geom ((13^2)^(n.factorization 13+1)) (lengthMultiple m n 13)
    rw [small,hs,geom_chunks]
    exact dvd_mul_of_dvd_left (by decide) _
  have wrong := reverse_prime_of_block hn hm H hit b13 (by decide : Nat.Prime 5) (by decide) v
  exact (mem_rising.mp H.rises).not_ge (mem_rising.mp wrong).le

end DivisorPilot.EulerRatio

-- FivePositiveSupport
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

/-- Two different receivers for each exact order at an odd-prime length
level of a paid square block. Counting is only within one geometric base;
distinct bases may share any receivers permitted by the formula. -/
theorem odd_prime_square_paid_capacity {t y h Q k n m : ℕ} (tp : t.Prime) (t2 : 2 < t)
    (big : t < y) (unit : t ∣ y^2-1) (pay : geom (y^2) h ∣ Q*powers k n m)
    (coeff : ∀ r, r.Prime → t ∣ r-1 → ¬r ∣ Q) :
    2*h.factorization t ≤ ((rising n m).filter (fun r => t ∣ r-1 ∧ ¬r ∣ y)).card := by
  classical
  let _ : Fact t.Prime := ⟨tp⟩
  let R := (rising n m).filter (fun r => t ∣ r-1 ∧ ¬r ∣ y)
  let layer := fun i : ℕ => R.filter (fun r => orderOf (((y^2):ℕ):ZMod r) = t^(i+1))
  have count (i : ℕ) (hi : i < h.factorization t) : 2 ≤ (layer i).card := by
    let z := y^(t^i)
    have epos : 0 < t^i := pow_pos tp.pos _
    have zbig : t < z := big.trans_le (Nat.le_self_pow epos.ne' y)
    have zs : z^2 = (y^2)^(t^i) := by
      change (y^(t^i))^2 = _
      simp only [←pow_mul,Nat.mul_comm (t^i) 2]
    have zu : t ∣ z^2-1 := by
      rw [zs]
      have dv := Nat.pow_sub_one_dvd_pow_sub_one (y^2) (one_dvd (t^i))
      rw [pow_one] at dv
      exact unit.trans dv
    have dh : t^(i+1) ∣ h :=
        (Nat.pow_dvd_pow t (show i+1 ≤ h.factorization t by omega)).trans (Nat.ordProj_dvd _ _)
    have zpay : geom (z^2) t ∣ Q*powers k n m := by
      obtain ⟨u,hu⟩ := dh
      rw [hu,geom_chunks,pow_succ t i,geom_chunks] at pay
      rw [zs]
      exact (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans pay)
    obtain ⟨r,s,ne,rr,ss⟩ := square_period_two_bases tp t2 zbig zu (dvd_refl t) zpay coeff
    have member (r : ℕ) (inc : r ∈ rising n m) (mod : t ∣ r-1)
        (ord : orderOf ((z^2:ℕ):ZMod r) = t) (off : ¬r ∣ z) : r ∈ layer i := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨inc,mod,fun p =>
          off (p.trans (dvd_pow_self y epos.ne'))⟩,?_⟩
      rw [zs,Nat.cast_pow] at ord
      have notone : ¬(((y^2:ℕ):ZMod r)^(t^i)) = 1 := fun eq =>
        tp.ne_one (ord.symm.trans (orderOf_eq_one_iff.mpr eq))
      have full := pow_orderOf_eq_one ((((y^2:ℕ):ZMod r)^(t^i)))
      rw [ord] at full
      exact orderOf_eq_prime_pow notone (by rwa [pow_succ t i,pow_mul])
    have sub : ({r,s}:Finset ℕ) ⊆ layer i := insert_subset (member r rr.1 rr.2.1 rr.2.2.1 rr.2.2.2)
      (singleton_subset_iff.mpr (member s ss.1 ss.2.1 ss.2.2.1 ss.2.2.2))
    simpa [ne] using card_le_card sub
  let J := range (h.factorization t)
  have disj : (J:Set ℕ).PairwiseDisjoint layer := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro r ri rj
    have eq := (mem_filter.mp ri).2.symm.trans (mem_filter.mp rj).2
    exact ne (Nat.add_right_cancel (Nat.pow_right_injective tp.two_le eq))
  have sub : J.biUnion layer ⊆ R := by
    intro r hr
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp mem).1
  calc
    _ = ∑ _i ∈ J, 2 := by simp [J,Nat.mul_comm]
    _ ≤ ∑ i ∈ J,(layer i).card := sum_le_sum (fun _ hi => count _ (mem_range.mp hi))
    _ ≤ _ := (card_biUnion disj).symm.le.trans (card_le_card sub)

private theorem pos_five_forbid {n m q t : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (mem : q ∈ (rising n m).erase 5)
    (pr : t.Prime) (dec : t ∈ rising m n) (free : ¬t ∣ 27) : ¬t ∣ alignedBlock 2 n m q := by
  intro bad
  have block : alignedBlock 2 n m q ∣ otherBlocks 2 5 n m := dvd_prod_of_mem _ mem
  have paid : t ∣ exceptionNumerator 2 5 n m := dvd_mul_of_dvd_right (bad.trans block) _
  rw [(five_square_ratio hn hm H hit).2.1] at paid
  have inc := prime_in_powers pr ((pr.dvd_mul.mp paid).resolve_left free)
  exact (mem_rising.mp inc).not_ge (mem_rising.mp dec).le

/-- Layout B forbids the two short odd periods at the positive 3-block:
13 occurs in its 3-period and 11 in its 5-period. -/
theorem five_positive_three_length_debt {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (b3 : 3 ∈ rising n m) :
    7 ≤ lengthMultiple n m 3 ∧ 27 ≤ 3+2*(n.factorization 3-m.factorization 3) ∧
      ¬2 ∣ lengthMultiple n m 3 ∧ ¬3 ∣ lengthMultiple n m 3 ∧ ¬5 ∣ lengthMultiple n m 3 := by
  obtain ⟨_,_,b13,layouts⟩ := five_square_partition hn hm H hit
  have b11 := (layouts.resolve_right (fun d => (mem_rising.mp b3).not_ge (mem_rising.mp d.2).le)).2
  have ordinary : 3 ∈ (rising n m).erase 5 := mem_erase.mpr ⟨by decide,b3⟩
  have odd := five_positive_odd hn hm H hit ordinary
  have fp := (five_four_changes hn hm H hit (t:=3) (by decide)).2
  rw [first_on b3] at fp
  have u2 := Nat.pow_right_injective (by decide : 2 ≤ 3)
      (show 3^(m.factorization 3+1) = 3^2 from fp)
  have no (r d : ℕ) (pr : r.Prime) (neg : r ∈ rising m n) (free : ¬r ∣ 27)
      (factor : r ∣ geom 81 d) : ¬d ∣ lengthMultiple n m 3 := by
    rintro ⟨v,hv⟩
    apply pos_five_forbid hn hm H hit ordinary pr neg free
    change r ∣ geom ((3^2)^(m.factorization 3+1)) (lengthMultiple n m 3)
    rw [u2,hv,geom_chunks]
    exact dvd_mul_of_dvd_left factor _
  have no3 := no 13 3 (by decide) b13 (by decide) (by decide)
  have no5 := no 11 5 (by decide) b11 (by decide) (by decide)
  obtain ⟨h,lh⟩ := H.other 3 b3 (by decide)
  have eq : lengthMultiple n m 3 = h := by
    rw [lengthMultiple,lh,Nat.mul_div_cancel_left _ (by omega)]
  have minlen := (aligned_length_floor b3 (H.other 3 b3 (by decide))).1
  have lb : 7 ≤ lengthMultiple n m 3 := by
    by_contra! small
    have cert : ∀ i ∈ range 7, 2 ≤ i → ¬2 ∣ i → ¬3 ∣ i → ¬5 ∣ i → False := by decide
    exact cert _ (mem_range.mpr small) minlen odd no3 no5
  rw [u2] at lh
  exact ⟨lb,by omega,odd,no3,no5⟩

private def positiveThreeReceipt (n m q : ℕ) : ℕ :=
  if q = 5 then (geom 25 (n.factorization 5+1)).factorization 3
  else (alignedBlock 2 n m q).factorization 3

private theorem positive_three_sum {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (b3 : 3 ∈ rising n m) :
    (∑ q ∈ (rising n m).erase 3, positiveThreeReceipt n m q) =
        3+2*(n.factorization 3-m.factorization 3) := by
  obtain ⟨j,_,x,rows⟩ := grid_value_rows hn hm (by decide : 2 ≤ 2) H hit
  rw [(five_square_ratio hn hm H hit).1] at x
  norm_num at x
  have ident : j = 1 := by exact_mod_cast (show (j:ℚ) = 1 by linarith)
  subst j
  have row := (rows 3).1
  have num : (27:ℕ).factorization 3 = 3 := by
    rw [show (27:ℕ) = 3^3 by decide,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      Nat.prime_three.factorization_self,mul_one]
  change (geom 25 (n.factorization 5+1)).factorization 3+_= (27:ℕ).factorization 3+_ at row
  rw [num] at row
  have total : (∑ q ∈ rising n m, positiveThreeReceipt n m q) =
      3+2*(n.factorization 3-m.factorization 3) := by
    rw [←add_sum_erase _ _ H.rises,←row]
    apply congrArg₂ (·+·)
    · simp [positiveThreeReceipt]
    · exact sum_congr rfl fun q h => by simp [positiveThreeReceipt,(mem_erase.mp h).1]
  obtain ⟨z,len⟩ := H.other 3 b3 (by decide)
  have cop := (block_coprime (k:=2) len).coprime_dvd_left (by decide : 3 ∣ 3^2)
  have self : positiveThreeReceipt n m 3 = 0 := by
    rw [positiveThreeReceipt,ite_eq_right (by decide : 3 ≠ 5)]
    exact Nat.factorization_eq_zero_of_not_dvd (Nat.prime_three.coprime_iff_not_dvd.mp cop)
  rw [←add_sum_erase _ _ b3,self,zero_add] at total
  exact total

private theorem positive_payer_cap {n m q y h : ℕ} (big : 3 < y) (cop : ¬3 ∣ y) (qh : q ∣ y)
    (pos : 0 < h) (paid : geom (y^2) h ∣ 27*powers 2 n m) :
    2*(geom (y^2) h).factorization 3 ≤ (((rising n m).filter (fun r => 3 ∣ r-1)).erase q).card := by
  have nz : (y:ZMod 3) ≠ 0 := fun z => cop ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have one : (y:ZMod 3)^2 = 1 := ZMod.pow_card_sub_one_eq_one nz
  have square : 1 < y^2 := one_lt_pow₀ (by omega : 1 < y) (by decide)
  have unit : 3 ∣ y^2-1 := (ZMod.natCast_eq_zero_iff _ 3).mp (by
    rw [Nat.cast_sub square.le,Nat.cast_pow,Nat.cast_one,one,sub_self])
  have eq : (geom (y^2) h).factorization 3 = h.factorization 3 := by
    simpa only [Nat.factorization_def _ Nat.prime_three] using
      Square27.geom_val_at_one Nat.prime_three (by decide) square pos unit
  have coeff (r : ℕ) (rp : r.Prime) (mod : 3 ∣ r-1) : ¬r ∣ 27 := by
    intro bad
    have rd := rp.dvd_of_dvd_pow (show r ∣ 3^3 from bad)
    have vr := ((Nat.dvd_prime Nat.prime_three).mp rd).resolve_left rp.ne_one
    exact (by decide : ¬3 ∣ 3-1) (vr ▸ mod)
  rw [eq]
  apply (odd_prime_square_paid_capacity Nat.prime_three (by decide) big unit paid coeff).trans
  apply card_le_card
  intro r mem
  obtain ⟨inc,mod,free⟩ := mem_filter.mp mem
  exact mem_erase.mpr ⟨fun e => free (e ▸ qh),mem_filter.mpr ⟨inc,mod⟩⟩

private theorem positive_three_payer {n m q : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (inc : q ∈ (rising n m).erase 3) :
    2*positiveThreeReceipt n m q ≤ (((rising n m).filter (fun r => 3 ∣ r-1)).erase q).card := by
  obtain ⟨ne,mem⟩ := mem_erase.mp inc
  have pay := (five_square_ratio hn hm H hit).2.1
  by_cases five : q = 5
  · subst q
    rw [positiveThreeReceipt,ite_eq_left rfl]
    apply positive_payer_cap (y:=5) (by decide) (by decide) (dvd_refl 5) (by omega)
    rw [←pay]; exact dvd_mul_right _ _
  · rw [positiveThreeReceipt,ite_eq_right five]
    have qp := rising_prime mem
    have b2 := (five_reverse_two_thirteen hn hm H hit).1
    have n2 : q ≠ 2 := fun e => (mem_rising.mp b2).not_ge (mem_rising.mp (e ▸ mem)).le
    have qbig : 3 < q := by
      have bound := qp.two_le
      omega
    let y := q^(m.factorization q+1)
    have ybig : 3 < y := qbig.trans_le (Nat.le_self_pow (by omega : m.factorization q+1 ≠ 0) q)
    have no : ¬3 ∣ y := fun d => ne (((Nat.dvd_prime qp).mp
        (Nat.prime_three.dvd_of_dvd_pow d)).resolve_left (by decide : 3 ≠ 1)).symm
    have sq : y^2 = (q^2)^(m.factorization q+1) := by simp [y,←pow_mul,Nat.mul_comm]
    have qy : q ∣ y := dvd_pow_self q (by omega)
    obtain ⟨v,eq⟩ := H.other q mem five
    have pos : 0 < lengthMultiple n m q := by
      rw [lengthMultiple,eq,Nat.mul_div_cancel_left _ (by omega)]; exact length_pos eq
    have gb : geom (y^2) (lengthMultiple n m q) ∣ 27*powers 2 n m := by
      rw [←pay,sq]
      have db : alignedBlock 2 n m q ∣ otherBlocks 2 5 n m :=
          dvd_prod_of_mem _ (mem_erase.mpr ⟨five,mem⟩)
      exact dvd_mul_of_dvd_right db _
    change 2*(geom ((q^2)^(m.factorization q+1)) (lengthMultiple n m q)).factorization 3 ≤ _
    rw [←sq]
    exact positive_payer_cap ybig no qy pos gb

/-- Whole-layout bound using the exact positive 3-budget and the incompatibility
of each recipient with its own block. No restriction on new or shared primes. -/
theorem five_positive_three_support {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (b3 : 3 ∈ rising n m) :
    let P := rising n m
    let R := P.filter (fun r => 3 ∣ r-1)
    2*(3+2*(n.factorization 3-m.factorization 3)) ≤ (P.card-2)*R.card ∧ 10 ≤ P.card := by
  let P := rising n m
  let T := P.erase 3
  let R := P.filter (fun r => 3 ∣ r-1)
  change 2*(3+2*(n.factorization 3-m.factorization 3)) ≤ (P.card-2)*R.card ∧ 10 ≤ P.card
  have sub : R ⊆ T := by
    intro r hr
    obtain ⟨h,mod⟩ := mem_filter.mp hr
    exact mem_erase.mpr ⟨fun eq => (by decide : ¬3 ∣ 3-1) (eq ▸ mod),h⟩
  have sub5 : R ⊆ T.erase 5 := by
    intro r hr
    exact mem_erase.mpr ⟨fun eq => (by decide : ¬3 ∣ 5-1) (eq ▸ (mem_filter.mp hr).2),sub hr⟩
  have f5 : 5 ∈ T := mem_erase.mpr ⟨by decide,H.rises⟩
  have c3 : T.card+1 = P.card := card_erase_add_one b3
  have c5 := card_erase_add_one f5
  have rc := card_le_card sub5
  have pen : (∑ q ∈ T, if q ∈ R then 1 else 0) = R.card := by
    have filt : T.filter (fun r => r ∈ R) = R := by
      ext r
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun x => sub x)
    rw [←sum_filter,filt]
    simp
  have point (q : ℕ) : (R.erase q).card + (if q ∈ R then 1 else 0) = R.card := by
    split_ifs with inR
    · exact card_erase_add_one inR
    · rw [erase_eq_of_notMem inR,add_zero]
  have add : (∑ q ∈ T,(R.erase q).card)+R.card = T.card*R.card := by
    conv_lhs => rw [←pen]
    rw [←sum_add_distrib,sum_congr rfl (fun q _ => point q),sum_const,nsmul_eq_mul,Nat.cast_id]
  have row := positive_three_sum hn hm H hit b3
  have supply := sum_le_sum (s:=T) (fun _ qmem => positive_three_payer hn hm H hit qmem)
  rw [←mul_sum,row] at supply
  change 2*(3+2*(n.factorization 3-m.factorization 3)) ≤ ∑ q ∈ T,(R.erase q).card at supply
  have replace : (P.card-2)*R.card+R.card = T.card*R.card := by
    rw [←Nat.succ_mul]
    exact congrArg (·*R.card) (by omega)
  have main : 2*(3+2*(n.factorization 3-m.factorization 3)) ≤ (P.card-2)*R.card := by omega
  refine ⟨main,?_⟩
  have debt := (five_positive_three_length_debt hn hm H hit b3).2.1
  by_contra! small
  have limit := Nat.mul_le_mul (show P.card-2 ≤ 7 by omega) (show R.card ≤ 7 by omega)
  omega

/-- At the smallest possible 3-multiplier the compulsory positive
primes 29 and 16493 cannot receive any 3-level. Otherwise the multiplier
is at least 11 and the doubled 3-demand is already at least 86. -/
theorem five_positive_three_eleven {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (b3 : 3 ∈ rising n m) :
    11 ≤ (rising n m).card ∧
    (lengthMultiple n m 3 = 7 → ({29,16493}:Finset ℕ) ⊆ rising n m) ∧
    (lengthMultiple n m 3 ≠ 7 → 11 ≤ lengthMultiple n m 3 ∧ 12 ≤ (rising n m).card) := by
  let P := rising n m
  let R := P.filter (fun r => 3 ∣ r-1)
  obtain ⟨lb,debt,odd,no3,_⟩ := five_positive_three_length_debt hn hm H hit b3
  have cap := (five_positive_three_support hn hm H hit b3).1
  change 2*(3+2*(n.factorization 3-m.factorization 3)) ≤ (P.card-2)*R.card at cap
  have fp := (five_four_changes hn hm H hit (t:=3) (by decide)).2
  rw [first_on b3] at fp
  have u2 := Nat.pow_right_injective (by decide : 2 ≤ 3)
      (show 3^(m.factorization 3+1) = 3^2 from fp)
  have force (seven : lengthMultiple n m 3 = 7) : ({29,16493}:Finset ℕ) ⊆ P := by
    intro r hr
    have row : r.Prime ∧ ¬r ∣ 27 ∧ (81:ZMod r) ≠ 1 ∧ (81:ZMod r)^7 = 1 := by
      fin_cases hr <;> exact ⟨by norm_num,by decide,by decide,by decide⟩
    have db : r ∣ alignedBlock 2 n m 3 := by
      change r ∣ geom ((3^2)^(m.factorization 3+1)) (lengthMultiple n m 3)
      rw [u2,seven]
      change r ∣ geom 81 7
      apply (ZMod.natCast_eq_zero_iff _ r).mp
      let _ : Fact r.Prime := ⟨row.1⟩
      have eq := geom_sum_mul (81:ZMod r) 7
      rw [row.2.2.2,sub_self] at eq
      have z := (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr row.2.2.1)
      simpa only [geom,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] using z
    have inc : 3 ∈ (rising n m).erase 5 := mem_erase.mpr ⟨by decide,b3⟩
    have pd : r ∣ otherBlocks 2 5 n m := db.trans (dvd_prod_of_mem (alignedBlock 2 n m) inc)
    have paid : r ∣ exceptionNumerator 2 5 n m := dvd_mul_of_dvd_right pd _
    rw [(five_square_ratio hn hm H hit).2.1] at paid
    exact prime_in_powers row.1 ((row.1.dvd_mul.mp paid).resolve_left row.2.1)
  have large (more : lengthMultiple n m 3 ≠ 7) : 11 ≤ lengthMultiple n m 3 ∧ 12 ≤ P.card := by
    have height : 11 ≤ lengthMultiple n m 3 := by
      by_contra! small
      have cert : ∀ i ∈ range 11, 7 ≤ i → i ≠ 7 → ¬2 ∣ i → ¬3 ∣ i → False := by decide
      exact cert _ (mem_range.mpr small) lb more odd no3
    obtain ⟨h,lh⟩ := H.other 3 b3 (by decide)
    have eq : lengthMultiple n m 3 = h := by
      rw [lengthMultiple,lh,Nat.mul_div_cancel_left _ (by omega)]
    rw [u2] at lh
    have need : 43 ≤ 3+2*(n.factorization 3-m.factorization 3) := by omega
    have miss : R ⊆ (P.erase 3).erase 5 := by
      intro r hr
      obtain ⟨inc,mod⟩ := mem_filter.mp hr
      exact mem_erase.mpr ⟨fun e => (by decide : ¬3 ∣ 5-1) (e ▸ mod),
        mem_erase.mpr ⟨fun e => (by decide : ¬3 ∣ 3-1) (e ▸ mod),inc⟩⟩
    have er3 : (P.erase 3).card+1 = P.card := card_erase_add_one b3
    have f5 : 5 ∈ P.erase 3 := mem_erase.mpr ⟨by decide,H.rises⟩
    have er5 := card_erase_add_one f5
    have rc := card_le_card miss
    refine ⟨height,?_⟩
    by_contra! bound
    have hi := Nat.mul_le_mul (show P.card-2 ≤ 9 by omega) (show R.card ≤ 9 by omega)
    omega
  refine ⟨?_,force,large⟩
  by_cases seven : lengthMultiple n m 3 = 7
  · let A : Finset ℕ := {3,5,29,16493}
    have ok := force seven
    have incl : A ⊆ P := by
      rw [show A = insert 3 (insert 5 {29,16493}) from rfl]
      exact insert_subset b3 (insert_subset H.rises ok)
    have sub : R ⊆ P\A := by
      intro r hr
      obtain ⟨inc,mod⟩ := mem_filter.mp hr
      have rows : ∀ i ∈ A, ¬3 ∣ i-1 := by decide
      exact mem_sdiff.mpr ⟨inc,fun inA => rows r inA mod⟩
    have le := card_le_card sub
    have total := card_sdiff_add_card_eq_card incl
    have num : A.card = 4 := by decide
    by_contra! few
    change P.card < 11 at few
    have hi := Nat.mul_le_mul (show P.card-2 ≤ 8 by omega) (show R.card ≤ 6 by omega)
    omega
  · exact (show 11 ≤ 12 by decide).trans (large seven).2

end DivisorPilot.EulerRatio

-- FiveClosure
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

/-- These decreasing primes beyond the obligatory head are absent from the smaller-exponent
input at their own prime. Shared decreasing primes are unrestricted. -/
def reverseFresh (n m : ℕ) := (rising m n).filter (fun q => 17 ≤ q ∧ n.factorization q = 0)

private theorem old_fourth_mass {s : Finset ℕ} (pr : ∀ q ∈ s, q.Prime)
    (large : ∀ q ∈ s, 17 ≤ q) : mass 4 s id < 1/36000 := by
  let low := fun q : ℕ => if 17 ≤ q then q else 0
  have head (q : ℕ) (h : q ∈ s) (_ : q < 211) : 0 < low q ∧ low q ≤ id q := by
    simp [low,large q h,(pr q h).pos]
  have cap := mass_certificate (e:=4) (D:=100000000000) (by decide : 2 ≤ 211)
    (by decide) (by decide) pr (fun _ _ => le_rfl) head
  have cert : capPrefix 100000000000 4 low 211 = 2764748 := by decide +kernel
  rw [cert] at cap
  exact cap.trans_lt (by norm_num)

private theorem fresh_mass_needed {n m : ℕ} {head : Finset ℕ} {X C : ℚ}
    (hx : 0 < X) (ratio : side 2 m n = X) (sub : head ⊆ rising m n)
    (splitHead : ∀ q ∈ rising m n, q ∉ head ↔ 17 ≤ q)
    (bound : (∏ q ∈ head, powerCap 2 (firstPower m n q)) ≤ C) :
    1-C/X < mass 2 (reverseFresh n m) id + 1/35000 := by
  let E := rising m n \ head
  let S := reverseFresh n m
  let O := E \ S
  let V := fun q => powerCap 2 (firstPower m n q)
  have inside {q} (hq : q ∈ E) : q ∈ rising m n := (mem_sdiff.mp hq).1
  have past {q} (hq : q ∈ E) : 17 ≤ q := (splitHead q (inside hq)).mp (mem_sdiff.mp hq).2
  have fs : S ⊆ E := by
    intro q h
    obtain ⟨inc,large,_⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨inc,(splitHead q inc).mpr large⟩
  have old {q} (h : q ∈ O) : q^2 ≤ firstPower m n q := by
    obtain ⟨e,no⟩ := mem_sdiff.mp h
    have exp : n.factorization q ≠ 0 :=
      fun z => no (mem_filter.mpr ⟨inside e,past e,z⟩)
    rw [first_on (inside e)]
    exact Nat.pow_le_pow_right (rising_prime (inside e)).pos (by omega)
  have oldCap := old_fourth_mass (s:=O)
    (fun _ h => rising_prime (inside (mem_sdiff.mp h).1)) (fun _ h => past (mem_sdiff.mp h).1)
  have loss := prod_loss E V (fun _ h => cap_ge_one
    ((rising_prime (inside h)).one_lt.trans_le (first_base ..)))
  simp only [V,powerCap,inv_inv,sub_sub_cancel] at loss
  rw [←sum_sdiff (f:=fun q => 1/(firstPower m n q:ℚ)^2) fs] at loss
  have oldSum : (∑ q ∈ O, 1/(firstPower m n q:ℚ)^2) ≤ mass 4 O id := by
    apply sum_le_sum
    intro q h
    have prime := rising_prime (inside (mem_sdiff.mp h).1)
    have le := Nat.pow_le_pow_left (old h) 2
    rw [←pow_mul] at le
    exact one_div_le_one_div_of_le (pow_pos (by exact_mod_cast prime.pos : (0:ℚ) < q) 4)
      (by exact_mod_cast le)
  have freshSum : (∑ q ∈ S, 1/(firstPower m n q:ℚ)^2) = mass 2 S id := by
    apply sum_congr rfl
    intro q h
    obtain ⟨inc,_,z⟩ := mem_filter.mp h
    simp [first_on inc,z]
  rw [freshSum] at loss
  have whole := side_square_cap m n
  rw [ratio,←prod_sdiff sub] at whole
  have pos : 0 < ∏ q ∈ E, V q := prod_pos (fun _ h => zero_lt_one.trans_le
    (cap_ge_one ((rising_prime (inside h)).one_lt.trans_le (first_base ..))))
  have up : X ≤ (∏ q ∈ E, V q)*C := whole.trans (mul_le_mul_of_nonneg_left bound pos.le)
  have hi : (∏ q ∈ E, V q)⁻¹ ≤ C/X := by
    rw [←one_div,div_le_div_iff₀ pos hx,one_mul,mul_comm]
    exact up
  change 1-(∏ q ∈ E, V q)⁻¹ ≤ (∑ q ∈ O, 1/(firstPower m n q:ℚ)^2) + mass 2 S id at loss
  change 1-C/X < mass 2 S id + 1/35000
  linarith only [hi,loss,oldSum,oldCap]

/-- A computable mass requirement for *all* new reverse primes past 13.
The error term covers every other decreasing prime, including arbitrarily large shared primes. -/
theorem five_reverse_fresh_mass {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) :
    (3 ∈ rising m n → 1-(507/490)/(27/26) < mass 2 (reverseFresh n m) id + 1/35000) ∧
    (11 ∈ rising m n → 1-(20449/19845)/(27/26) < mass 2 (reverseFresh n m) id + 1/35000) := by
  obtain ⟨a7,b2,b13,dist⟩ := five_square_partition hn hm H hit
  have opposite {q} (a : q ∈ rising n m) (b : q ∈ rising m n) :=
      (mem_rising.mp a).not_ge (mem_rising.mp b).le
  have short : ∀ q ∈ range 17, q.Prime →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by decide
  have fp (q : ℕ) (small : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11) :=
      (five_four_changes hn hm H hit small).2
  have f2 := fp 2 (by decide)
  have f3 := fp 3 (by decide)
  have f11 := fp 11 (by decide)
  have f13 : firstPower n m 13 = 13 := by
    rw [←first_swap n m,first_on b13,(five_new_thirteen hn hm H hit).2]; decide
  norm_num at f2 f3 f11
  constructor
  · intro b3
    have a11 := (dist.resolve_left (fun h => opposite h.1 b3)).1
    apply fresh_mass_needed (head:={2,3,13}) (by norm_num) (five_square_ratio hn hm H hit).1
    · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro b2 ⟨b3,b13⟩
    · intro q b
      constructor
      · intro no
        by_contra! small
        rcases short q (mem_range.mpr small) (rising_prime b) with rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first
          | exact no (by decide)
          | exact opposite H.rises b
          | exact opposite a7 b
          | exact opposite a11 b
      · intro large
        simp only [mem_insert,mem_singleton]; omega
    · rw [first_swap n m]
      norm_num [prod_insert,powerCap,f2,f3,f13]
  · intro b11
    have a3 := (dist.resolve_right (fun h => opposite h.1 b11)).1
    apply fresh_mass_needed (head:={2,11,13}) (by norm_num) (five_square_ratio hn hm H hit).1
    · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro b2 ⟨b11,b13⟩
    · intro q b
      constructor
      · intro no
        by_contra! small
        rcases short q (mem_range.mpr small) (rising_prime b) with rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first
          | exact no (by decide)
          | exact opposite H.rises b
          | exact opposite a7 b
          | exact opposite a3 b
      · intro large
        simp only [mem_insert,mem_singleton]; omega
    · rw [first_swap n m]
      norm_num [prod_insert,powerCap,f2,f11,f13]

private theorem square_mass_card {s : Finset ℕ} {a : ℕ} (ha : 0 < a)
    (small : ∀ q ∈ s, a ≤ q) : mass 2 s id ≤ (s.card:ℚ)/(a:ℚ)^2 := by
  calc
    _ ≤ ∑ _q ∈ s, (1/(a:ℚ)^2) := by
      apply sum_le_sum
      intro q h
      exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_left (small q h) 2)
    _ = _ := by simp [div_eq_mul_inv]

private theorem mass_large_member {s : Finset ℕ} {q a T c : ℕ} (h : q ∈ s)
    (card : s.card ≤ c+1) (ha : 0 < a) (ht : 0 < T) (large : T ≤ q)
    (floor : ∀ r ∈ s, a ≤ r) :
    mass 2 s id ≤ 1/(T:ℚ)^2 + (c:ℚ)/(a:ℚ)^2 := by
  have old := square_mass_card (s:=s.erase q) ha (fun r hr => floor r (mem_of_mem_erase hr))
  have le : (s.erase q).card ≤ c := by have := card_erase_add_one h; omega
  have rle : ((s.erase q).card:ℚ)/(a:ℚ)^2 ≤ (c:ℚ)/(a:ℚ)^2 := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have one : 1/(q:ℚ)^2 ≤ 1/(T:ℚ)^2 :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.pow_le_pow_left large 2)
  unfold mass at *
  rw [←add_sum_erase s _ h]
  exact add_le_add one (old.trans rle)

/-- Any decreasing 11 rules out the three simultaneous new decreasing primes 17, 19, 23.
The product of just the first two terms of the six required factors exceeds 27/26. -/
theorem five_eleven_no_reverse_triple {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (b11 : 11 ∈ rising m n) :
    ¬({17,19,23}:Finset ℕ) ⊆ reverseFresh n m := by
  intro triple
  have s17 := triple (show 17 ∈ ({17,19,23}:Finset ℕ) by decide)
  have s19 := triple (show 19 ∈ ({17,19,23}:Finset ℕ) by decide)
  have s23 := triple (show 23 ∈ ({17,19,23}:Finset ℕ) by decide)
  have inc (q : ℕ) (h : q ∈ reverseFresh n m) : q ∈ rising m n := (mem_filter.mp h).1
  have fresh (q : ℕ) (h : q ∈ reverseFresh n m) : firstPower m n q = q := by
    simp [first_on (inc q h),(mem_filter.mp h).2.2]
  obtain ⟨_,b2,b13,_⟩ := five_square_partition hn hm H hit
  let K : Finset ℕ := {2,11,13,17,19,23}
  have sub : K ⊆ rising m n := by
    simpa only [K,insert_subset_iff,singleton_subset_iff] using
      And.intro b2 ⟨b11,b13,inc 17 s17,inc 19 s19,inc 23 s23⟩
  have low := subset_first_product (by decide : 0 < 2) sub (fun q h => H.reverse q (sub h))
  rw [(five_square_ratio hn hm H hit).1] at low
  have f2 := (five_four_changes hn hm H hit (t:=2) (by decide)).2
  have f11 := (five_four_changes hn hm H hit (t:=11) (by decide)).2
  norm_num at f2 f11
  rw [←first_swap n m] at f2 f11
  have f13 : firstPower m n 13 = 13 := by
    rw [first_on b13,(five_new_thirteen hn hm H hit).2]
    decide
  norm_num [K,prod_insert,f2,f11,f13,fresh 17 s17,fresh 19 s19,fresh 23 s23] at low

/-- If at most two new reverse primes occur beyond 13 in layout I, both identities
are bounded. In layout II even three cannot suffice. -/
theorem five_reverse_fresh_count {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) :
    (3 ∈ rising m n → 2 ≤ (reverseFresh n m).card ∧
      ((reverseFresh n m).card ≤ 2 → ∀ q ∈ reverseFresh n m, q ≤ 83)) ∧
    (11 ∈ rising m n → 4 ≤ (reverseFresh n m).card) := by
  let s := reverseFresh n m
  have large (q : ℕ) (h : q ∈ s) : 17 ≤ q := (mem_filter.mp h).2.1
  have pr (q : ℕ) (h : q ∈ s) := rising_prime (mem_filter.mp h).1

  have masspair := five_reverse_fresh_mass hn hm H hit
  constructor
  · intro b3
    have need := masspair.1 b3
    change 1-(507/490)/(27/26) < mass 2 s id + 1/35000 at need
    constructor
    · change 2 ≤ s.card
      by_contra! bad
      have c : (s.card:ℚ) ≤ 1 := by exact_mod_cast (show s.card ≤ 1 by omega)
      have high := square_mass_card (by decide : 0 < 17) large
      linarith only [need,high,c]
    · intro card q h
      by_contra! big
      have ge : 85 ≤ q := by
        have nq : q ≠ 84 := fun e => (show ¬ Nat.Prime 84 by decide) (e ▸ pr q h)
        omega
      have limit := mass_large_member (c:=1) h card
          (by decide : 0 < 17) (by decide : 0 < 85) ge large
      linarith only [need,limit]
  · intro b11
    change 4 ≤ s.card
    by_contra! bad
    have card : s.card ≤ 3 := by omega
    have need := masspair.2 b11
    change 1-(20449/19845)/(27/26) < mass 2 s id + 1/35000 at need
    let U : Finset ℕ := {17,19,23,29,31}
    have small : s ⊆ U := by
      intro q h
      have lt : q < 37 := by
        by_contra! big
        have limit := mass_large_member (c:=2) h card
            (by decide : 0 < 17) (by decide : 0 < 37) big large
        linarith only [need,limit]
      have test : ∀ q ∈ range 37, 17 ≤ q → q.Prime → q ∈ U := by decide
      exact test q (mem_range.mpr lt) (large q h) (pr q h)
    have cert : ∀ t ∈ U.powerset, t.card ≤ 3 →
        1-(20449/19845)/(27/26) < mass 2 t id + 1/35000 →
        17 ∈ t ∧ 19 ∈ t ∧ 23 ∈ t := by decide +kernel
    obtain ⟨s17,s19,s23⟩ := cert s (mem_powerset.mpr small) card need
    exact five_eleven_no_reverse_triple hn hm H hit b11 (by
      simpa only [insert_subset_iff,singleton_subset_iff] using And.intro s17 ⟨s19,s23⟩)

private abbrev sqJump (a b q : ℕ) := jump (q^2) (b.factorization q) (a.factorization q)

private theorem sqJump_cap {a b q : ℕ} (mem : q ∈ rising a b) :
    sqJump a b q ≤ powerCap 2 (firstPower a b q) := by
  have cap := jump_lt (one_lt_pow₀ (rising_prime mem).one_lt (by decide : 2 ≠ 0))
      (mem_rising.mp mem).le
  rw [cap_formula ((rising_prime mem).one_lt.trans_le (first_base ..))]
  have eqn : ((q^2:ℕ):ℚ)^(b.factorization q+1) = (firstPower a b q:ℚ)^2 := by
    simp only [first_on mem,Nat.cast_pow,←pow_mul,Nat.mul_comm 2]
  rw [eqn] at cap
  exact cap.le

/-- Removing the marked primes from the reciprocal fourth-power tail improves its
bound by their full fourth-power mass. The geometrical factors on K remain exact. -/
private theorem marked_old_tail {a b : ℕ} {K M : Finset ℕ} (sub : K ⊆ rising a b)
    (big : ∀ q ∈ rising a b \ K, 17 ≤ q)
    (old : ∀ q ∈ rising a b \ K, q^2 ≤ firstPower a b q)
    (pm : ∀ q ∈ M, q.Prime) (bm : ∀ q ∈ M, 17 ≤ q) (apart : Disjoint (rising a b \ K) M) :
    side 2 a b * (1-1/36000+mass 4 M id) < ∏ q ∈ K, sqJump a b q := by
  let D := rising a b \ K
  have pd (q : ℕ) (hq : q ∈ D) := rising_prime (mem_sdiff.mp hq).1
  have both := old_fourth_mass (s:=D ∪ M)
    (fun q h => (mem_union.mp h).elim (pd q) (pm q))
    (fun q h => (mem_union.mp h).elim (big q) (bm q))
  have split : mass 4 (D ∪ M) id = mass 4 D id + mass 4 M id := sum_union apart
  rw [split] at both
  let V := fun q => powerCap 2 (q^2)
  have ones (q : ℕ) (h : q ∈ D) : 1 ≤ V q := cap_ge_one (one_lt_pow₀ (pd q h).one_lt (by decide))
  have loss := prod_loss D V ones
  simp only [V,powerCap,inv_inv,sub_sub_cancel,Nat.cast_pow,←pow_mul] at loss
  have limit : 1 - (∏ q ∈ D, V q)⁻¹ ≤ mass 4 D id := by
    simpa only [V,powerCap,mass,id_eq,Nat.cast_pow,←pow_mul] using loss
  have pos : 0 < ∏ q ∈ D, V q := prod_pos (fun q h => zero_lt_one.trans_le (ones q h))
  have safe : 0 < 1-1/36000+mass 4 M id := by
    have nonneg : 0 ≤ mass 4 M id := sum_nonneg (fun _ _ => by positivity)
    linarith only [nonneg]
  have inv : 1-1/36000+mass 4 M id < (∏ q ∈ D,V q)⁻¹ := by linarith only [both,limit]
  rw [←one_div,lt_div_iff₀ pos] at inv
  have cap : (∏ q ∈ D,sqJump a b q) ≤ ∏ q ∈ D,V q := by
    apply prod_le_prod₀
    · intro q h
      exact (zero_lt_one.trans (jump_one_lt (one_lt_pow₀ (pd q h).one_lt (by decide : 2 ≠ 0))
        (mem_rising.mp (mem_sdiff.mp h).1))).le
    · intro q h
      exact (sqJump_cap (mem_sdiff.mp h).1).trans
        (cap_antitone (one_lt_pow₀ (pd q h).one_lt (by decide)) (old q h))
  have hpos : 0 < ∏ q ∈ K,sqJump a b q := prod_pos (fun q h => zero_lt_one.trans
    (jump_one_lt (one_lt_pow₀ (rising_prime (sub h)).one_lt (by decide : 2 ≠ 0))
        (mem_rising.mp (sub h))))
  change (∏ q ∈ rising a b,sqJump a b q)*_ < _
  rw [←prod_sdiff sub]
  change ((∏ q ∈ D,sqJump a b q)*_)*_ < _
  have rest := (mul_le_mul_of_nonneg_left cap safe.le).trans_lt inv
  simpa only [mul_left_comm,mul_comm,mul_assoc,one_mul] using (mul_lt_mul_of_pos_right rest hpos)

private def headFloor (v : ℕ) (short : Bool) : ℚ :=
  factor 64 2 * factor (v^2) (if short then 1 else 2) * factor 169 2

private def headCeil (v : ℕ) (short : Bool) : ℚ :=
  powerCap 2 8 * (if short then factor (v^2) 1 else powerCap 2 v) * powerCap 2 13

/-- Simultaneous lower and upper product tests. The set of all new primes is retained
exactly. Every other changing prime outside the fixed head can have any exponent. -/
private theorem reverse_head_sandwich {n m z v : ℕ}
    (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (b3 : z ∈ rising m n) (z2 : z ≠ 2) (z13 : z ≠ 13)
    (head : ({2,z,13}:Finset ℕ) ⊆ rising m n)
    (cut : ∀ q ∈ rising m n, q ∉ ({2,z,13}:Finset ℕ) ↔ 17 ≤ q)
    (f2 : firstPower m n 2 = 8) (f3 : firstPower m n z = v) (f13 : firstPower m n 13 = 13) :
    let S := reverseFresh n m
    let short := decide (lengthMultiple m n z = 2)
    headFloor v short * (∏ q ∈ S, (1+1/(q:ℚ)^2)) ≤ 27/26 ∧
      (27/26)*(1-1/36000+mass 4 S id) < headCeil v short * ∏ q ∈ S,powerCap 2 q := by
  let S := reverseFresh n m
  let K := ({2,z,13}:Finset ℕ) ∪ S
  let short := decide (lengthMultiple m n z = 2)
  have fs (q : ℕ) (h : q ∈ S) : q ∈ rising m n := (mem_filter.mp h).1
  have fresh (q : ℕ) (h : q ∈ S) : firstPower m n q = q := by
    simp [first_on (fs q h),(mem_filter.mp h).2.2]
  have apart : Disjoint ({2,z,13}:Finset ℕ) S := by
    rw [Finset.disjoint_left]
    intro q h t
    exact (cut q (fs q t)).mpr (mem_filter.mp t).2.1 h
  have sub : K ⊆ rising m n := union_subset head (fun _ h => fs _ h)
  have b2 := head (show 2 ∈ ({2,z,13}:Finset ℕ) by simp)
  have b13 := head (show 13 ∈ ({2,z,13}:Finset ℕ) by simp)
  have low (q : ℕ) (mem : q ∈ rising m n) := aligned_length_floor mem (H.reverse q mem)
  have pv : 1 < v := f3 ▸ (rising_prime b3).one_lt.trans_le (first_base z m n)
  have vv := one_lt_pow₀ pv (by decide : 2 ≠ 0)
  have h2 := (low 2 b2).1
  have h3 := (low z b3).1
  have h13 := (low 13 b13).1
  have odd2 := (five_reverse_two_cost hn hm H hit).2.1
  have odd13 := reverse_thirteen_odd hn hm H hit
  have jhead : headFloor v short ≤ ∏ q ∈ ({2,z,13}:Finset ℕ),sqJump m n q := by
    have L2 : factor 64 2 ≤ sqJump m n 2 := by
      rw [sqJump,(low 2 b2).2,f2]
      exact factor_mono (by decide) (by omega)
    have L13 : factor 169 2 ≤ sqJump m n 13 := by
      rw [sqJump,(low 13 b13).2,f13]
      exact factor_mono (by decide) (by omega)
    have L3 : factor (v^2) (if short then 1 else 2) ≤ sqJump m n z := by
      rw [sqJump,(low z b3).2,f3]
      apply factor_mono vv
      by_cases eq : lengthMultiple m n z = 2
      · simp only [short,eq,decide_true,ite_true,Nat.reduceSub,le_refl]
      · simp only [short,decide_eq_false eq,Bool.false_eq_true,ite_false]
        omega
    rw [show (∏ q ∈ ({2,z,13}:Finset ℕ),sqJump m n q) = sqJump m n 2*sqJump m n z*sqJump m n 13 by
      simp [prod_insert,z13,Ne.symm z2,mul_assoc]]
    unfold headFloor
    have p2 := factor_pos (by decide : 0 < 64) 2
    have p3 := factor_pos (zero_lt_one.trans vv) (if short then 1 else 2)
    have p13 := factor_pos (by decide : 0 < 169) 2
    exact mul_le_mul (mul_le_mul L2 L3 p3.le (p2.le.trans L2)) L13 p13.le
      (mul_nonneg (p2.le.trans L2) (p3.le.trans L3))
  have uhead : (∏ q ∈ ({2,z,13}:Finset ℕ),sqJump m n q) ≤ headCeil v short := by
    have U2 := sqJump_cap b2
    have U13 := sqJump_cap b13
    rw [f2] at U2
    rw [f13] at U13
    have U3 : sqJump m n z ≤ (if short then factor (v^2) 1 else powerCap 2 v) := by
      by_cases e : lengthMultiple m n z = 2
      · rw [sqJump,(low z b3).2,f3]
        simp [short,e]
      · simpa [short,e,f3] using sqJump_cap b3
    rw [show (∏ q ∈ ({2,z,13}:Finset ℕ),sqJump m n q) = sqJump m n 2*sqJump m n z*sqJump m n 13 by
      simp [prod_insert,z13,Ne.symm z2,mul_assoc]]
    unfold headCeil
    have jp (q : ℕ) (h : q ∈ rising m n) : 0 ≤ sqJump m n q := (zero_lt_one.trans
      (jump_one_lt (one_lt_pow₀ (rising_prime h).one_lt (by decide : 2 ≠ 0)) (mem_rising.mp h))).le
    exact mul_le_mul (mul_le_mul U2 U3 (jp z b3) ((jp 2 b2).trans U2))
      U13 (jp 13 b13) (mul_nonneg ((jp 2 b2).trans U2) ((jp z b3).trans U3))
  have tailBig (q : ℕ) (hq : q ∈ rising m n \ K) := (cut q (mem_sdiff.mp hq).1).mp
    (fun hh => (mem_sdiff.mp hq).2 (mem_union_left S hh))
  have old (q : ℕ) (hq : q ∈ rising m n \ K) : q^2 ≤ firstPower m n q := by
    have mem := (mem_sdiff.mp hq).1
    have e : n.factorization q ≠ 0 := fun z => (mem_sdiff.mp hq).2 (mem_union_right _
      (mem_filter.mpr ⟨mem,tailBig q hq,z⟩))
    rw [first_on mem]
    exact Nat.pow_le_pow_right (rising_prime mem).pos (by omega)
  have upper := marked_old_tail (M:=S) sub tailBig old (fun q h => rising_prime (fs q h))
    (fun _ h => (mem_filter.mp h).2.1) (Finset.disjoint_left.mpr (by
      intro q h t; exact (mem_sdiff.mp h).2 (mem_union_right _ t)))
  change side 2 m n * _ < ∏ q ∈ ({2,z,13}:Finset ℕ) ∪ S,sqJump m n q at upper
  rw [(five_square_ratio hn hm H hit).1,prod_union apart] at upper
  have us : (∏ q ∈ S,sqJump m n q) ≤ ∏ q ∈ S,powerCap 2 q := by
    apply prod_le_prod₀
    · exact fun q h => (zero_lt_one.trans (jump_one_lt
        (one_lt_pow₀ (rising_prime (fs q h)).one_lt (by decide : 2 ≠ 0))
            (mem_rising.mp (fs q h)))).le
    · intro q h; simpa [fresh q h] using sqJump_cap (fs q h)
  have ls : (∏ q ∈ S,(1+1/(q:ℚ)^2)) ≤ ∏ q ∈ S,sqJump m n q := by
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro q h; simpa [fresh q h] using first_aligned_jump
        (by decide : 0 < 2) (fs q h) (H.reverse q (fs q h))
  have V (q : ℕ) (h : q ∈ rising m n) : 1 ≤ sqJump m n q :=
    (jump_one_lt (one_lt_pow₀ (rising_prime h).one_lt (by decide : 2 ≠ 0)) (mem_rising.mp h)).le
  have subProd := prod_le_prod_of_subset_of_one_le₀ (f:=sqJump m n) sub
    (fun q h => zero_le_one.trans (V q (sub h))) (fun q h _ => V q h)
  change (∏ q ∈ ({2,z,13}:Finset ℕ) ∪ S,_) ≤ side 2 m n at subProd
  rw [(five_square_ratio hn hm H hit).1,prod_union apart] at subProd
  exact ⟨(mul_le_mul jhead ls (prod_nonneg fun _ _ => by positivity)
    (prod_nonneg fun q h => zero_le_one.trans (V q (head h)))).trans subProd,
    upper.trans_le (mul_le_mul uhead us (prod_nonneg fun q h => zero_le_one.trans (V q (fs q h)))
      ((prod_nonneg fun q h => zero_le_one.trans (V q (head h))).trans uhead))⟩

/-- If a finite marked set contains the fixed head and all new reverse primes,
the square caps on that set can be replaced by any proved first-power lower bounds.
This retains the contribution removed from the fourth-power tail even when a marked
prime is absent from the reverse side. -/
private theorem reverse_marked_jumps {n m : ℕ} {head M : Finset ℕ} {V : ℕ → ℚ}
    (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m) (hit : F 2 n = F 2 m)
    (cut : ∀ q ∈ rising m n, q ∉ head ↔ 17 ≤ q)
    (cover : reverseFresh n m ⊆ M) (pm : ∀ q ∈ M, q.Prime) (bm : ∀ q ∈ M, 17 ≤ q)
    (valid : ∀ q ∈ head ∪ M, 1 ≤ V q)
    (upper : ∀ q ∈ rising m n, q ∈ head ∪ M → sqJump m n q ≤ V q) :
    (27/26)*(1-1/36000+mass 4 M id) < ∏ q ∈ head ∪ M,V q := by
  let A := head ∪ M
  let K := rising m n ∩ A
  have sub : K ⊆ rising m n := inter_subset_left
  have absent {q} (h : q ∈ rising m n \ K) : q ∉ A :=
    fun mem => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1,mem⟩)
  have big (q : ℕ) (h : q ∈ rising m n \ K) := (cut q (mem_sdiff.mp h).1).mp
    (fun head => absent h (mem_union_left M head))
  have old (q : ℕ) (h : q ∈ rising m n \ K) : q^2 ≤ firstPower m n q := by
    have mem := (mem_sdiff.mp h).1
    have e : n.factorization q ≠ 0 := fun z => absent h
      (mem_union_right _ (cover (mem_filter.mpr ⟨mem,big q h,z⟩)))
    rw [first_on mem]
    exact Nat.pow_le_pow_right (rising_prime mem).pos (by omega)
  have top := marked_old_tail sub big old pm bm (Finset.disjoint_left.mpr (by
    intro q h m; exact absent h (mem_union_right _ m)))
  rw [(five_square_ratio hn hm H hit).1] at top
  have cmp : (∏ q ∈ K,sqJump m n q) ≤ ∏ q ∈ K,V q := by
    apply prod_le_prod₀
    · exact fun q h => (zero_lt_one.trans (jump_one_lt
        (one_lt_pow₀ (rising_prime (sub h)).one_lt (by decide : 2 ≠ 0)) (mem_rising.mp (sub h)))).le
    · exact fun q h => upper q (sub h) (mem_inter.mp h).2
  exact top.trans_le (cmp.trans (prod_le_prod_of_subset_of_one_le₀
      (show K ⊆ A from inter_subset_right)
    (fun q h => zero_le_one.trans (valid q (mem_inter.mp h).2)) (fun q h _ => valid q h)))

private theorem layoutB_setup {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (b11 : 11 ∈ rising m n) :
    ({2,11,13}:Finset ℕ) ⊆ rising m n ∧
    (∀ q ∈ rising m n, q ∉ ({2,11,13}:Finset ℕ) ↔ 17 ≤ q) ∧
    firstPower m n 2 = 8 ∧ firstPower m n 11 = 11 ∧ firstPower m n 13 = 13 := by
  obtain ⟨a7,b2,b13,dist⟩ := five_square_partition hn hm H hit
  have opp {q} (a : q ∈ rising n m) (b : q ∈ rising m n) :=
      (mem_rising.mp a).not_ge (mem_rising.mp b).le
  have a3 := (dist.resolve_right (fun h => opp h.1 b11)).1
  have f2 := (five_four_changes hn hm H hit (t:=2) (by decide)).2
  have f11 := (five_four_changes hn hm H hit (t:=11) (by decide)).2
  norm_num at f2 f11
  refine ⟨?_,?_,(first_swap n m).symm ▸ f2,(first_swap n m).symm ▸ f11,?_⟩
  · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro b2 ⟨b11,b13⟩
  · intro q mem
    constructor
    · intro no
      by_contra! small
      have cert : ∀ t ∈ range 17, t.Prime →
          t ∈ ({2,11,13}:Finset ℕ) ∨ t = 3 ∨ t = 5 ∨ t = 7 := by decide
      rcases cert q (mem_range.mpr small) (rising_prime mem) with h|rfl|rfl|rfl
      exacts [no h,opp a3 mem,opp H.rises mem,opp a7 mem]
    · intro l; simp only [mem_insert,mem_singleton]; omega
  · rw [first_on b13,(five_new_thirteen hn hm H hit).2]; decide

private theorem layoutB_four_small {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (b11 : 11 ∈ rising m n) (four : (reverseFresh n m).card = 4) :
    reverseFresh n m ⊆ ({17,19,23,29,31,37,41,43,47,53,59}:Finset ℕ) := by
  let S := reverseFresh n m
  let P : Finset ℕ := {17,19,23}
  have prime (r : ℕ) (m : r ∈ S) := rising_prime (mem_filter.mp m).1
  have big (r : ℕ) (m : r ∈ S) : 17 ≤ r := (mem_filter.mp m).2.1
  have forbidden := five_eleven_no_reverse_triple hn hm H hit b11
  have need := (five_reverse_fresh_mass hn hm H hit).2 b11
  change 1-(20449/19845)/(27/26) < mass 2 S id + 1/35000 at need
  intro q h
  have lt : q < 61 := by
    by_contra! ge
    let T := S.erase q
    let U := T ∩ P
    have sub : U ⊆ T := inter_subset_left
    have pm : U ⊆ P := inter_subset_right
    have miss : ¬P ⊆ U := fun all => forbidden (fun r hr => mem_of_mem_erase (sub (all hr)))
    have cardT : T.card = 3 := by rw [card_erase_of_mem h,four]
    have identity := card_sdiff_add_card_eq_card sub
    have card : (T\U).card = 3-U.card := by omega
    have rem := square_mass_card (s:=T\U) (by decide : 0 < 29) (by
      intro r hr
      have t := (mem_sdiff.mp hr).1
      have orig := mem_of_mem_erase t
      by_contra! tiny
      have table : ∀ r ∈ range 29, 17 ≤ r → r.Prime → r ∈ P := by decide
      exact (mem_sdiff.mp hr).2
          (mem_inter.mpr ⟨t,table r (mem_range.mpr tiny) (big r orig) (prime r orig)⟩))
    rw [card] at rem
    have eqn : mass 2 (T\U) id + mass 2 U id = mass 2 T id := sum_sdiff sub
    have tab : ∀ L ∈ P.powerset, ¬P ⊆ L → mass 2 L id + ((3-L.card:ℕ):ℚ)/29^2 ≤
        1/17^2+1/19^2+1/29^2 := by decide +kernel
    have smallUpper := tab U (mem_powerset.mpr pm) miss
    have qterm : 1/(q:ℚ)^2 ≤ 1/61^2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.pow_le_pow_left ge 2)
    have total : 1/(q:ℚ)^2 + mass 2 T id = mass 2 S id := add_sum_erase S (fun i => 1/(i:ℚ)^2) h
    linarith only [eqn,total,smallUpper,qterm,need,rem]
  have table : ∀ t ∈ range 61, 17 ≤ t → t.Prime →
      t ∈ ({17,19,23,29,31,37,41,43,47,53,59}:Finset ℕ) := by decide
  exact table q (mem_range.mpr lt) (big q h) (prime q h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
/-- Layout II with its minimum count of four new reverse primes has just one
possible set of identities and a fixed length at 11. All shared primes are allowed. -/
theorem five_four_fresh_identities {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (b11 : 11 ∈ rising m n) (four : (reverseFresh n m).card = 4) :
    reverseFresh n m = {17,19,31,43} ∧ lengthMultiple m n 11 = 2 := by
  let S := reverseFresh n m
  let U : Finset ℕ := {17,19,23,29,31,37,41,43,47,53,59}
  have su : S ⊆ U := layoutB_four_small hn hm H hit b11 four
  obtain ⟨head,cut,f2,f11,f13⟩ := layoutB_setup hn hm H hit b11
  have bounds := reverse_head_sandwich hn hm H hit b11 (by decide) (by decide) head cut f2 f11 f13
  let pass := fun (small : Bool) (T : Finset ℕ) =>
    headFloor 11 small*(∏ q ∈ T,(1+1/(q:ℚ)^2)) ≤ 27/26 ∧
      (27/26)*(1-1/36000+mass 4 T id) < headCeil 11 small*∏ q ∈ T,powerCap 2 q
  change pass (decide (lengthMultiple m n 11 = 2)) S at bounds
  have cert : ∀ T ∈ U.powersetCard 4, (¬pass false T) ∧
      (pass true T → T = {17,19,31,43}) := by decide +kernel
  obtain ⟨no,ident⟩ := cert S (mem_powersetCard.mpr ⟨su,four⟩)
  by_cases short : lengthMultiple m n 11 = 2
  · exact ⟨ident (by simpa only [short,decide_true] using bounds),short⟩
  · exact False.elim (no (by simpa only [decide_eq_false short] using bounds))

private def fourReverseCap (shortTwo shortNineteen sharedTwentyThree : Bool) (q : ℕ) : ℚ :=
  if q = 2 then (if shortTwo then factor 64 2 else powerCap 2 8) else
  if q = 11 then factor 121 1 else
  if q = 19 ∧ shortNineteen then factor 361 1 else
  if q = 23 then powerCap 2 (if sharedTwentyThree then 23^2 else 23^3) else powerCap 2 q

set_option maxRecDepth 8192 in
/-- At the minimum count of four in layout II, the small length at 2 and the small
length at 19 are both impossible. A shared 23 of shorter exponent one is compulsory. -/
theorem five_four_fresh_lengths {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (b11 : 11 ∈ rising m n) (four : (reverseFresh n m).card = 4) :
    5 ≤ lengthMultiple m n 2 ∧ 3 ≤ lengthMultiple m n 19 ∧
      23 ∈ rising m n ∧ n.factorization 23 = 1 := by
  obtain ⟨ids,len11⟩ := five_four_fresh_identities hn hm H hit b11 four
  obtain ⟨head,cut,f2,f11,f13⟩ := layoutB_setup hn hm H hit b11
  let M : Finset ℕ := {17,19,23,31,43}
  let K : Finset ℕ := {2,11,13,17,19,23,31,43}
  have fixed : ({2,11,13}:Finset ℕ) ∪ M = K := by decide
  let A := decide (lengthMultiple m n 2 = 3)
  let B := decide (lengthMultiple m n 19 = 2)
  let C := decide (23 ∈ rising m n ∧ n.factorization 23 = 1)
  have fresh19 : 19 ∈ reverseFresh n m := by rw [ids]; decide
  have at19 := (mem_filter.mp fresh19).1
  have f19 : firstPower m n 19 = 19 := by rw [first_on at19,(mem_filter.mp fresh19).2.2]; decide
  have at2 := head (show 2 ∈ ({2,11,13}:Finset ℕ) by decide)
  have fresh23 : n.factorization 23 ≠ 0 ∨ 23 ∉ rising m n := by
    by_cases mem : 23 ∈ rising m n
    · left
      intro z
      have h : 23 ∈ reverseFresh n m := mem_filter.mpr ⟨mem,by decide,z⟩
      rw [ids] at h; exact (by decide : 23 ∉ ({17,19,31,43}:Finset ℕ)) h
    · exact Or.inr mem
  have valid : ∀ a b c : Bool, ∀ q ∈ K, 1 ≤ fourReverseCap a b c q := by decide +kernel
  have upper := reverse_marked_jumps (M:=M) (V:=fourReverseCap A B C) hn hm H hit cut
    (by rw [ids]; decide) (by decide) (by decide) (by rw [fixed]; exact valid A B C) (by
      intro q mem _
      have len := (aligned_length_floor mem (H.reverse q mem)).2
      unfold fourReverseCap
      split_ifs with q2 e2 q11 b19 q23 e23
      · subst q
        have eq : lengthMultiple m n 2 = 3 := of_decide_eq_true e2
        rw [sqJump,len,f2,eq]; exact le_rfl
      · subst q; simpa only [f2] using sqJump_cap mem
      · subst q; rw [sqJump,len,len11,f11]; exact le_rfl
      · obtain ⟨rfl,b⟩ := b19
        have eq : lengthMultiple m n 19 = 2 := of_decide_eq_true b
        rw [sqJump,len,f19,eq]; exact le_rfl
      · subst q
        have eq : 23 ∈ rising m n ∧ n.factorization 23 = 1 := of_decide_eq_true e23
        apply (sqJump_cap mem).trans
        apply cap_antitone (by decide : 1 < 23^2)
        rw [first_on mem,eq.2]
      · subst q
        have no : n.factorization 23 ≠ 1 := fun eq => e23 (decide_eq_true
            (show 23 ∈ rising m n ∧ n.factorization 23 = 1 from ⟨mem,eq⟩))
        have nz := fresh23.resolve_right (fun bad => bad mem)
        apply (sqJump_cap mem).trans
        apply cap_antitone (by decide : 1 < 23^3)
        rw [first_on mem]; exact Nat.pow_le_pow_right (by decide : 0 < 23) (by omega)
      · exact (sqJump_cap mem).trans (cap_antitone (rising_prime mem).one_lt (first_base ..)))
  rw [fixed] at upper
  have cert : ∀ a b c : Bool,
      (27/26)*(1-1/36000+mass 4 M id) < (∏ q ∈ K,fourReverseCap a b c q) →
      a = false ∧ b = false ∧ c = true := by decide +kernel
  obtain ⟨no2,no19,yes⟩ := cert A B C upper
  have n2 : lengthMultiple m n 2 ≠ 3 := of_decide_eq_false no2
  have n19 : lengthMultiple m n 19 ≠ 2 := of_decide_eq_false no19
  have h2 := (aligned_length_floor at2 (H.reverse 2 at2)).1
  have h19 := (aligned_length_floor at19 (H.reverse 19 at19)).1
  have odd2 := (five_reverse_two_cost hn hm H hit).2.1
  exact ⟨by omega,by omega,of_decide_eq_true yes⟩

/-- For a prime t = 2*l+1 with l prime, the order of a nonzero square is 1 or l.
This function records the full valuation, including extra factors of t in the length. -/
def halfPrimeReceipt (t l y h : ℕ) : ℕ :=
  if (y:ZMod t)^2 = 1 then h.factorization t
  else if l ∣ h then (geom (y^2) l).factorization t+(h/l).factorization t else 0

theorem half_prime_square_value {t l y h : ℕ} (tp : t.Prime) (lp : l.Prime) (half : t-1 = 2*l)
    (gt : 2 < t) (base : 1 < y) (nz : ¬t ∣ y) (pos : 0 < h) :
    (geom (y^2) h).factorization t = halfPrimeReceipt t l y h := by
  let _ : Fact t.Prime := ⟨tp⟩
  have nonzero : (y:ZMod t) ≠ 0 := fun z => nz ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have power : ((y:ZMod t)^2)^l = 1 := by
    rw [←pow_mul,←half]; exact ZMod.pow_card_sub_one_eq_one nonzero
  have receipt := block_period_value (x:=y^2) tp gt (one_lt_pow₀ base (by decide)) pos
  simp only [Nat.cast_pow] at receipt
  rcases (Nat.dvd_prime lp).mp (orderOf_dvd_of_pow_eq_one power) with d1|dl
  · rw [halfPrimeReceipt,ite_eq_left (orderOf_eq_one_iff.mp d1)]
    simpa only [d1,one_dvd,ite_true,geom,Finset.sum_range_one,pow_zero,Nat.factorization_one,
      Finsupp.zero_apply,zero_add,Nat.div_one] using receipt
  · have non : (y:ZMod t)^2 ≠ 1 := fun e => lp.ne_one (dl.symm.trans (orderOf_eq_one_iff.mpr e))
    simpa only [halfPrimeReceipt,ite_eq_right non,dl] using receipt

private theorem square_geom_at {a b q : ℕ} (mem : q ∈ rising a b) :
    alignedBlock 2 a b q = geom ((firstPower a b q)^2) (lengthMultiple a b q) := by
  simp only [alignedBlock,lengthMultiple,first_on mem,←pow_mul,Nat.mul_comm 2]

/-- Additional shared base 61 and the exact reverse 23 account in the minimum
four-new layout. The two proposed length channels refer to an actual contributing block. -/
theorem five_four_fresh_twenty_three {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (b11 : 11 ∈ rising m n) (four : (reverseFresh n m).card = 4) :
    61 ∈ rising m n ∧ 0 < n.factorization 61 ∧
    (∑ q ∈ (rising m n).erase 23, halfPrimeReceipt 23 11 (firstPower m n q)
        (lengthMultiple m n q)) = 4*(lengthMultiple m n 23-1) ∧
    ∃ q ∈ (rising m n).erase 23, q ≠ 11 ∧ 0 < (alignedBlock 2 m n q).factorization 23 ∧
      ((((firstPower m n q:ℕ):ZMod 23)^2 = 1 ∧ 23 ∣ lengthMultiple m n q) ∨
       (((firstPower m n q:ℕ):ZMod 23)^2 ≠ 1 ∧ 11 ∣ lengthMultiple m n q)) := by
  obtain ⟨ids,h11⟩ := five_four_fresh_identities hn hm H hit b11 four
  obtain ⟨_,_,mem23,v23⟩ := five_four_fresh_lengths hn hm H hit b11 four
  have f11 := (five_four_changes hn hm H hit (t:=11) (by decide)).2
  norm_num at f11
  have at11 : alignedBlock 2 m n 11 = 122 := by
    rw [square_geom_at b11,first_swap n m,f11,h11]; decide
  have dv : 61 ∣ alignedBlock 2 m n 11 := by rw [at11]; decide
  have den : 61 ∣ 26*alignedProduct 2 m n :=
      dvd_mul_of_dvd_right (dv.trans (dvd_prod_of_mem _ b11)) _
  rw [(five_square_ratio hn hm H hit).2.2] at den
  have mem61 := prime_in_powers (by decide : Nat.Prime 61)
    (((by decide : Nat.Prime 61).dvd_mul.mp den).resolve_left (by decide))
  have shared : 0 < n.factorization 61 := by
    by_contra! h
    have new61 : 61 ∈ reverseFresh n m := mem_filter.mpr ⟨mem61,by decide,by omega⟩
    rw [ids] at new61; exact (by decide : 61 ∉ ({17,19,31,43}:Finset ℕ)) new61
  have receipts (q : ℕ) (mem : q ∈ (rising m n).erase 23) :
      (alignedBlock 2 m n q).factorization 23 = halfPrimeReceipt 23 11
          (firstPower m n q) (lengthMultiple m n q) := by
    obtain ⟨ne,inc⟩ := mem_erase.mp mem
    have prime := rising_prime inc
    have nd : ¬23 ∣ firstPower m n q := by
      rw [first_on inc]
      intro d
      have eq := ((Nat.dvd_prime prime).mp
          ((by decide : Nat.Prime 23).dvd_of_dvd_pow d)).resolve_left (by decide)
      exact ne eq.symm
    rw [square_geom_at inc]
    exact half_prime_square_value (by decide) (by decide) (by decide) (by decide)
      (prime.one_lt.trans_le (first_base ..)) nd
          (by have := (aligned_length_floor inc (H.reverse q inc)).1; omega)
  obtain ⟨j,_,x,rows⟩ := grid_value_rows hn hm (by decide : 2 ≤ 2) H hit
  rw [(five_square_ratio hn hm H hit).1] at x
  norm_num at x
  have j1 : j = 1 := by exact_mod_cast (show (j:ℚ) = 1 by linarith)
  subst j
  have row := (rows 23).2
  change (26:ℕ).factorization 23 + _ = (27:ℕ).factorization 23 + _ at row
  obtain ⟨h,len⟩ := H.reverse 23 mem23
  have lh : lengthMultiple m n 23 = h := by
    rw [lengthMultiple,len,Nat.mul_div_cancel_left _ (by omega)]
  have self : (alignedBlock 2 m n 23).factorization 23 = 0 := by
    have cop := (block_coprime (k:=2) len).coprime_dvd_left (by decide : 23 ∣ 23^2)
    exact Nat.factorization_eq_zero_of_not_dvd
        (((by decide : Nat.Prime 23).coprime_iff_not_dvd).mp cop)
  rw [Nat.factorization_eq_zero_of_not_dvd
      (by decide : ¬23 ∣ 26),Nat.factorization_eq_zero_of_not_dvd
    (by decide : ¬23 ∣ 27),zero_add,zero_add,←add_sum_erase
        (rising m n) _ mem23,self,zero_add] at row
  have mult : 2*(m.factorization 23-n.factorization 23) = 4*(lengthMultiple m n 23-1) := by
    rw [v23] at len ⊢; rw [lh]; omega
  rw [mult] at row
  have hge := (aligned_length_floor mem23 (H.reverse 23 mem23)).1
  have paid : ∃ q ∈ (rising m n).erase 23, 0 < (alignedBlock 2 m n q).factorization 23 := by
    by_contra! bad
    have zero := sum_eq_zero (fun q hq => Nat.eq_zero_of_le_zero (bad q hq))
    omega
  obtain ⟨q,mem,positive⟩ := paid
  have ne : q ≠ 11 := by
    rintro rfl; rw [at11,Nat.factorization_eq_zero_of_not_dvd
        (by decide : ¬23 ∣ 122)] at positive; omega
  refine ⟨mem61,shared,(sum_congr rfl receipts).symm.trans row,q,mem,ne,positive,?_⟩
  rw [receipts q mem,halfPrimeReceipt] at positive
  split_ifs at positive with one dv
  · exact Or.inl ⟨one,by
      by_contra nd
      rw [Nat.factorization_eq_zero_of_not_dvd nd] at positive; omega⟩
  · exact Or.inr ⟨one,dv⟩
  · omega

/-- Away from the order-one residue, a prime-length sum is itself prime to that
length. The two coprime odd-period factors can then be used without a unit hypothesis. -/
private theorem prime_length_channel {l r x : ℕ} (lp : l.Prime) (rp : r.Prime) (ne : r ≠ l)
    (dv : r ∣ geom x l) : l ∣ r-1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  have z := (ZMod.natCast_eq_zero_iff _ r).mpr dv
  simp only [geom,Nat.cast_sum,Nat.cast_pow] at z
  have spec := geom_sum_mul (x:ZMod r) l
  rw [z,zero_mul] at spec
  have power := sub_eq_zero.mp spec.symm
  have nx : (x:ZMod r) ≠ 0 := by
    intro h
    rw [h,zero_pow lp.ne_zero] at power
    exact zero_ne_one power
  have exactOrder := ((Nat.dvd_prime lp).mp (orderOf_dvd_of_pow_eq_one power)).resolve_left (by
    intro d
    rw [orderOf_eq_one_iff.mp d] at z
    have div := (ZMod.natCast_eq_zero_iff _ r).mp (by simpa using z)
    exact ne (((Nat.dvd_prime lp).mp div).resolve_left rp.ne_one))
  exact exactOrder ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nx)

/-- For an odd prime period, at least one same-side order witness avoids any one
specified odd prime. The square may have arbitrary residue modulo the period. -/
theorem prime_period_companion {l y h Q k a b t : ℕ} (lp : l.Prime) (ltwo : 2 < l)
    (yp : l < y) (tp : t.Prime) (t2 : 2 < t) (len : l ∣ h)
    (pay : geom (y^2) h ∣ Q*powers k a b)
    (coeff : ∀ r, r.Prime → l ∣ r-1 → ¬r ∣ Q) :
    ∃ r ∈ rising a b, r ≠ t ∧ l ∣ r-1 := by
  by_cases unit : l ∣ y^2-1
  · obtain ⟨r,s,ne,one,two⟩ := square_period_two_bases lp ltwo yp unit len pay coeff
    by_cases rt : r = t
    · exact ⟨s,two.1,by subst t; exact ne.symm,two.2.1⟩
    · exact ⟨r,one.1,rt,one.2.1⟩
  let _ : Fact l.Prime := ⟨lp⟩
  have free : ¬l ∣ geom (y^2) l := by
    intro f
    have z := (ZMod.natCast_eq_zero_iff _ l).mpr f
    simp only [geom,Nat.cast_sum,Nat.cast_pow] at z
    have s := geom_sum_mul ((y:ZMod l)^2) l
    rw [z,zero_mul] at s
    have pow := sub_eq_zero.mp s.symm
    have nx : (y:ZMod l)^2 ≠ 0 := by
      intro h
      rw [h,zero_pow lp.ne_zero] at pow
      exact zero_ne_one pow
    have ltOne := ZMod.pow_card_sub_one_eq_one nx
    have one : (y:ZMod l)^2 = 1 := by
      calc
        _ = ((y:ZMod l)^2)^(l-1+1) := by rw [pow_succ ((y:ZMod l)^2) (l-1),ltOne,one_mul]
        _ = 1 := by simpa only [Nat.sub_add_cancel lp.one_le] using pow
    exact unit ((ZMod.natCast_eq_zero_iff _ l).mp (by
      rw [Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ y)),Nat.cast_pow,Nat.cast_one,one,sub_self]))
  obtain ⟨m,odd⟩ := lp.odd_of_ne_two ltwo.ne'
  obtain ⟨A,B,fac,gap,ha,hb⟩ := Square27.split_geom_odd (by omega : 0 < m) odd yp
  have into : geom (y^2) l ∣ Q*powers k a b := by
    obtain ⟨v,lv⟩ := len
    rw [lv,geom_chunks] at pay
    exact (dvd_mul_right _ _).trans pay
  have get (N : ℕ) (big : l < N) (div : N ∣ geom (y^2) l) (away : ¬t ∣ N) :
      ∃ r ∈ rising a b, r ≠ t ∧ l ∣ r-1 := by
    let r := N.minFac
    have pr : r.Prime := Nat.minFac_prime (by omega)
    have rd : r ∣ N := Nat.minFac_dvd N
    have cong := prime_length_channel lp pr
        (fun e => free ((e ▸ rd : l ∣ N).trans div)) (rd.trans div)
    exact ⟨r,prime_in_powers pr ((pr.dvd_mul.mp ((rd.trans div).trans into)).resolve_left
      (coeff r pr cong)),fun e => away (e ▸ rd),cong⟩
  by_cases atA : t ∣ A
  · have notB : ¬t ∣ B := by
      intro db
      have both : t ∣ A*(y-1)+2 := by rw [gap]; exact dvd_mul_of_dvd_left db _
      have d2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left atA (y-1))).mp both
      exact t2.not_ge (Nat.le_of_dvd (by decide) d2)
    exact get B hb (fac ▸ dvd_mul_left B A) notB
  · exact get A ha (fac ▸ dvd_mul_right A B) atA

/-- The critical 23 account forces an additional *shared* reverse prime in one of
two nontrivial congruence classes, distinct from the already compulsory shared 61. -/
theorem five_four_fresh_extra_shared {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (H : OneException 5 n m)
    (hit : F 2 n = F 2 m) (b11 : 11 ∈ rising m n) (four : (reverseFresh n m).card = 4) :
    ∃ r ∈ rising m n, 47 ≤ r ∧ r ≠ 61 ∧ 0 < n.factorization r ∧ (11 ∣ r-1 ∨ 23 ∣ r-1) := by
  obtain ⟨ids,len11⟩ := five_four_fresh_identities hn hm H hit b11 four
  obtain ⟨_,_,_,q,mem,ne11,_,choice⟩ := five_four_fresh_twenty_three hn hm H hit b11 four
  obtain ⟨ne23,inc⟩ := mem_erase.mp mem
  obtain ⟨head,cut,f2,f11,f13⟩ := layoutB_setup hn hm H hit b11
  let y := firstPower m n q
  let h := lengthMultiple m n q
  have block : geom (y^2) h ∣ 27*powers 2 m n := by
    rw [←(five_square_ratio hn hm H hit).2.2,←square_geom_at inc]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ inc) _
  have obtainPrime : ∃ r ∈ rising m n, r ≠ 23 ∧ (11 ∣ r-1 ∨ 23 ∣ r-1) := by
    rcases choice with ⟨one,div⟩|⟨_,div⟩
    · have y23 : 23 < y := by
        by_contra! bad
        have qb := (first_base q m n).trans bad
        have small : ∀ i ∈ range 24, 1 < i → (i:ZMod 23)^2 = 1 → i = 22 := by decide +kernel
        have eq22 := small y (mem_range.mpr (by omega))
            ((rising_prime inc).one_lt.trans_le (first_base ..)) one
        have d22 : q ∣ 22 := eq22 ▸ (show q ∣ y by rw [show y =
            firstPower m n q from rfl,first_on inc]; exact dvd_pow_self _ (by omega))
        have qChoice : q = 2 ∨ q = 11 := by
          have c : ∀ i ∈ range 24, i.Prime → i ∣ 22 → i = 2 ∨ i = 11 := by decide
          exact c q (mem_range.mpr (by omega)) (rising_prime inc) d22
        rcases qChoice with rfl|rfl
        · dsimp [y] at eq22; omega
        · exact ne11 rfl
      obtain ⟨r,hr,ne,cong⟩ := prime_period_companion (y:=y) (t:=23) (by decide : Nat.Prime 23)
        (by decide) y23 (by decide) (by decide) div block (by
          intro r rp c dvd
          have table : ∀ i ∈ range 28, i.Prime → 23 ∣ i-1 → ¬i ∣ 27 := by decide
          exact table r (mem_range.mpr
              (by have := Nat.le_of_dvd (by decide : 0 < 27) dvd; omega)) rp c dvd)
      exact ⟨r,hr,ne,Or.inr cong⟩
    · by_cases large : 11 < y
      · obtain ⟨r,hr,ne,cong⟩ := prime_period_companion (y:=y) (t:=23) (by decide : Nat.Prime 11)
          (by decide) large (by decide) (by decide) div block (by
            intro r rp c dvd
            have table : ∀ i ∈ range 28, i.Prime → 11 ∣ i-1 → ¬i ∣ 27 := by decide
            exact table r (mem_range.mpr
                (by have := Nat.le_of_dvd (by decide : 0 < 27) dvd; omega)) rp c dvd)
        exact ⟨r,hr,ne,Or.inl cong⟩
      · have small : q ≤ 11 := (first_base q m n).trans (Nat.le_of_not_gt large)
        have m := (cut q inc).not.mpr (show ¬17 ≤ q by omega)
        have ih := Classical.not_not.mp m
        simp only [mem_insert,mem_singleton] at ih
        have eq2 : q = 2 := ih.resolve_right (by rintro (e|e); exact ne11 e; omega)
        subst q
        obtain ⟨v,len⟩ := div
        have d : 67 ∣ geom (y^2) h := by
          dsimp [y,h]; rw [f2,len,geom_chunks]; exact dvd_mul_of_dvd_left (by decide +kernel) _
        exact ⟨67,prime_in_powers (by decide : Nat.Prime 67)
          (((by decide : Nat.Prime 67).dvd_mul.mp (d.trans block)).resolve_left
              (by decide)),by decide,by decide⟩
  obtain ⟨r,memr,ne,cong⟩ := obtainPrime
  have ge : 47 ≤ r := by
    by_contra! small
    have table : ∀ i ∈ range 47, i.Prime → i ≠ 23 → ¬(11 ∣ i-1 ∨ 23 ∣ i-1) := by decide
    exact table r (mem_range.mpr small) (rising_prime memr) ne cong
  have avoid : r ≠ 61 := by rintro rfl; exact (by decide : ¬(11 ∣ 61-1 ∨ 23 ∣ 61-1)) cong
  have old : 0 < n.factorization r := by
    by_contra! z
    have fresh : r ∈ reverseFresh n m := mem_filter.mpr ⟨memr,by omega,by omega⟩
    rw [ids] at fresh; simp only [mem_insert,mem_singleton] at fresh; omega
  exact ⟨r,memr,ge,avoid,old,cong⟩

end DivisorPilot.EulerRatio

-- FiveWeighted
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

private theorem head_tail_bound {s M : Finset ℕ} {f v : ℕ → ℚ}
    (nonneg : ∀ q ∈ s, 0 ≤ f q) (ones : ∀ q ∈ M, 1 ≤ v q)
    (mark : ∀ q ∈ s, q ∈ M → f q ≤ v q) :
    (∏ q ∈ s,f q) ≤ (∏ q ∈ M,v q) * ∏ q ∈ s \ M,f q := by
  rw [←prod_inter_mul_prod_sdiff s M f]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun q h => nonneg q (mem_sdiff.mp h).1))
  exact (prod_le_prod₀ (fun q h => nonneg q (mem_inter.mp h).1)
    (fun q h => mark q (mem_inter.mp h).1 (mem_inter.mp h).2)).trans
    (prod_le_prod_of_subset_of_one_le₀ inter_subset_right
      (fun q h => zero_le_one.trans (ones q (mem_inter.mp h).2)) (fun q h _ => ones q h))

private theorem jump_cap_at_first {a b q : ℕ} (inc : q ∈ rising a b) :
    jump (q^2) (b.factorization q) (a.factorization q) ≤ powerCap 2 (firstPower a b q) := by
  rw [cap_formula ((rising_prime inc).one_lt.trans_le (first_base ..))]
  have ub := jump_lt (one_lt_pow₀ (rising_prime inc).one_lt (by decide : 2 ≠ 0))
      (mem_rising.mp inc).le
  have fp : ((q^2:ℕ):ℚ)^(b.factorization q+1) = (firstPower a b q:ℚ)^2 := by
    simp only [first_on inc,Nat.cast_pow,←pow_mul,Nat.mul_comm 2]
  rw [fp] at ub
  exact ub.le

private theorem fourth_cap (q : ℕ) : powerCap 4 q = powerCap 2 (q^2) := by
  simp only [powerCap,Nat.cast_pow,←pow_mul]

/-- Finite prime fourth-power caps are bounded by the evaluated zeta
series, independently of the number or size of primes. -/
theorem finite_fourth_prime_cap (s : Finset ℕ) (pr : ∀ q ∈ s,q.Prime) :
    (∏ q ∈ s,powerCap 4 q) < 108232324/100000000 := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (1:ℝ)/(n:ℝ)^4
    map_one' := by norm_num
    map_mul' := by intro a b; simp [mul_pow,mul_comm] }
  have sum : Summable f := hasSum_zeta_four.summable
  have filter : s.filter Nat.Prime = s := filter_eq_self.mpr pr
  have eq := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers sum s
  rw [filter] at eq
  have bound := Summable.tsum_subtype_le (fun n : ℕ => (1:ℝ)/(n:ℝ)^4) (Nat.factoredNumbers s)
    (fun _ => by positivity) hasSum_zeta_four.summable
  rw [hasSum_zeta_four.tsum_eq] at bound
  have re : (∏ q ∈ s,((1:ℝ)-1/(q:ℝ)^4)⁻¹) ≤ Real.pi^4/90 := eq.le.trans bound
  have p : Real.pi < (3.141592654 : ℝ) := by linarith only [Real.pi_lt_d20]
  have p4 := pow_lt_pow_left₀ p Real.pi_pos.le (by decide : 4 ≠ 0)
  have ub : Real.pi^4/90 < (108232324:ℝ)/100000000 := by nlinarith only [p4]
  apply (Rat.cast_lt (K:=ℝ)).mp
  unfold powerCap
  push_cast
  exact re.trans_lt ub

private def bWindow : Finset ℕ := {29,37,41}

private def bMarked : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43}

private def bCap (q : ℕ) : ℚ :=
  if q ∈ ({3,5,7}:Finset ℕ) then 1 else if q = 2 then powerCap 2 8 else
  if q = 11 then factor 121 1 else if q = 23 then powerCap 2 529 else
  if q ∈ bWindow then powerCap 2 (q^3) else powerCap 2 q

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
/-- In the minimum four-new layout with 11 decreasing, a further shared
decreasing prime has shorter exponent exactly one at 29, 37, or 41. -/
theorem five_four_fresh_another_small_shared {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (b11 : 11 ∈ rising m n)
    (four : (reverseFresh n m).card = 4) :
    ∃ q ∈ ({29,37,41}:Finset ℕ), q ∈ rising m n ∧ n.factorization q = 1 := by
  by_contra none
  obtain ⟨ids,h11⟩ := five_four_fresh_identities hn hm H hit b11 four
  obtain ⟨_,_,b23,e23⟩ := five_four_fresh_lengths hn hm H hit b11 four
  obtain ⟨a7,_,_,cs⟩ := five_square_partition hn hm H hit
  have a3 := (cs.resolve_right (fun z => (mem_rising.mp b11).not_ge (mem_rising.mp z.1).le)).1
  have positive : ({3,5,7}:Finset ℕ) ⊆ rising n m := by
    simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨a3,H.rises,a7⟩
  have f2 := (five_four_changes hn hm H hit (t:=2) (by decide)).2
  have f11 := (five_four_changes hn hm H hit (t:=11) (by decide)).2
  rw [←first_swap n m] at f2 f11
  norm_num at f2 f11
  let S := rising m n
  let D := S \ bMarked
  let J := fun q : ℕ => jump (q^2) (n.factorization q) (m.factorization q)
  have old (q : ℕ) (b : q ∈ S) (large : 17 ≤ q) (ne : q ∉ ({17,19,31,43}:Finset ℕ)) :
      n.factorization q ≠ 0 := by
    intro z
    have mem : q ∈ reverseFresh n m := mem_filter.mpr ⟨b,large,z⟩
    exact ne (ids ▸ mem)
  have f0 (q : ℕ) (b : q ∈ S) : 0 ≤ J q := (zero_lt_one.trans (jump_one_lt
    (one_lt_pow₀ (rising_prime b).one_lt (by decide : 2 ≠ 0)) (mem_rising.mp b))).le
  have pm : ∀ q ∈ bMarked,q.Prime := by decide
  have cap1 (q : ℕ) (h : q ∈ bMarked) : 1 ≤ bCap q := by
    unfold bCap; split_ifs <;> first | rfl | exact cap_ge_one (by decide : 1 < 8) |
      exact cap_ge_one (by decide : 1 < 529) |
      exact cap_ge_one (one_lt_pow₀ (pm q h).one_lt (by decide)) |
      exact cap_ge_one (pm q h).one_lt | norm_num [factor,geom,sum_range_succ]
  have mark (q : ℕ) (b : q ∈ S) (_ : q ∈ bMarked) : J q ≤ bCap q := by
    unfold bCap
    split_ifs with plus q2 q11 q23 win
    · exact ((mem_rising.mp b).not_ge (mem_rising.mp (positive plus)).le).elim
    · subst q; simpa only [f2] using jump_cap_at_first b
    · subst q
      have eq := (aligned_length_floor b11 (H.reverse 11 b11)).2
      rw [f11,h11] at eq
      exact eq.le
    · subst q
      have val : firstPower m n 23 = 529 := by rw [first_on b23,e23]; decide
      simpa only [val] using jump_cap_at_first b
    · have cert : ∀ u ∈ bWindow,17 ≤ u ∧ u ∉ ({17,19,31,43}:Finset ℕ) := by decide
      have n0 := old q b (cert q win).1 (cert q win).2
      have n1 : n.factorization q ≠ 1 := fun low => none ⟨q,win,b,low⟩
      apply (jump_cap_at_first b).trans
          (cap_antitone (one_lt_pow₀ (rising_prime b).one_lt (by decide)) ?_)
      rw [first_on b]; exact Nat.pow_le_pow_right (rising_prime b).pos (by omega)
    · exact (jump_cap_at_first b).trans (cap_antitone (rising_prime b).one_lt (first_base ..))
  have tall (q : ℕ) (h : q ∈ D) : J q ≤ powerCap 4 q := by
    obtain ⟨b,out⟩ := mem_sdiff.mp h
    have large : 17 ≤ q := by
      by_contra! small
      have cert : ∀ r ∈ range 17, r.Prime → r ∈ bMarked := by decide
      exact out (cert q (mem_range.mpr small) (rising_prime b))
    have ne : q ∉ ({17,19,31,43}:Finset ℕ) :=
        fun z => out ((by decide : ({17,19,31,43}:Finset ℕ) ⊆ bMarked) z)
    rw [fourth_cap]
    apply (jump_cap_at_first b).trans
        (cap_antitone (one_lt_pow₀ (rising_prime b).one_lt (by decide)) ?_)
    rw [first_on b]; exact Nat.pow_le_pow_right (rising_prime b).pos
        (by have := old q b large ne; omega)
  have dcap := prod_le_prod₀ (fun q (h : q ∈ D) => f0 q (mem_sdiff.mp h).1) tall
  have head := head_tail_bound f0 cap1 mark
  have all := head.trans (mul_le_mul_of_nonneg_left dcap
    (prod_nonneg (fun r h => zero_le_one.trans (cap1 r h))))
  change side 2 m n ≤ _ at all
  rw [(five_square_ratio hn hm H hit).1] at all
  have dm : Disjoint D bMarked := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have budget := finite_fourth_prime_cap (D ∪ bMarked) (fun q h =>
    (mem_union.mp h).elim (fun r => rising_prime (mem_sdiff.mp r).1) (pm q))
  rw [prod_union dm] at budget
  have mp := prod_pos (fun q h => zero_lt_one.trans_le (fourth_cap q ▸ cap_ge_one
    (one_lt_pow₀ (pm q h).one_lt (by decide : 2 ≠ 0))))
  have vp := prod_pos (fun q h => zero_lt_one.trans_le (cap1 q h))
  have cert : (108232324/100000000:ℚ) * (∏q ∈ bMarked,bCap q) ≤
      (27/26)*(∏q ∈ bMarked,powerCap 4 q) := by
    norm_num [bMarked,bWindow,bCap,powerCap,factor,geom,prod_insert,prod_singleton,sum_range_succ]
  linarith only [mul_lt_mul_of_pos_right budget vp, mul_le_mul_of_nonneg_right all mp.le,cert]

end DivisorPilot.EulerRatio

-- FiveSharedWindow
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

/-- A distinct odd prime of order 2^(i+2) is present at each binary length
level of a square geometric block with odd root. -/
private theorem binary_square_prime {y h i : ℕ} (big : 1 < y) (odd : Odd y)
    (level : 2^(i+1) ∣ h) : ∃ r, r.Prime ∧ r ∣ geom (y^2) h ∧ 4 ∣ r-1 ∧
      orderOf (y:ZMod r) = 2^(i+2) := by
  let z := y^(2^i)
  have zp : 1 < z := one_lt_pow₀ big (by positivity)
  obtain ⟨v,vz⟩ := odd.pow (n:=2^i)
  change z = 2*v+1 at vz
  have vz0 : 0 < v := by omega
  let B := 2*(v^2+v)+1
  have bp : 1 < B := by dsimp [B]; nlinarith only [vz0]
  let r := B.minFac
  have rp : r.Prime := Nat.minFac_prime bp.ne'
  let _ : Fact (Nat.Prime r) := ⟨rp⟩
  have rb : r ∣ B := Nat.minFac_dvd B
  have rn : r ≠ 2 := fun e => (show ¬2 ∣ B by dsimp [B];omega) (e ▸ rb)
  have rbig : 2 < r := by have := rp.two_le; omega
  have re : r ∣ z^2+1 := by
    have factor : z^2+1 = 2*B := by rw [vz]; dsimp [B];ring
    exact factor ▸ dvd_mul_of_dvd_right rb _
  have idz : z^2 = (y^2)^(2^i) := by
    change (y^(2^i))^2 = (y^2)^(2^i)
    simp only [←pow_mul,Nat.mul_comm (2^i) 2]
  have cast := (ZMod.natCast_eq_zero_iff _ r).mpr re
  change ((z^2+1:ℕ):ZMod r) = 0 at cast
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at cast
  have zn : (z:ZMod r)^2 = -1 := eq_neg_of_add_eq_zero_left cast
  have minus : (y:ZMod r)^(2^(i+1)) = -1 := by
    rw [pow_succ,pow_mul]
    simpa only [z,Nat.cast_pow] using zn
  have not_one : ¬(y:ZMod r)^(2^(i+1)) = 1 := by
    rw [minus]
    intro bad
    have two : (2:ZMod r) = 0 := by linear_combination -bad
    have dv : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp two
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  have full : (y:ZMod r)^(2^((i+1)+1)) = 1 := by rw [pow_succ,pow_mul,minus]; norm_num
  have ord := orderOf_eq_prime_pow (p:=2) not_one full
  have ynz : (y:ZMod r) ≠ 0 := fun zero => by simp [zero] at full
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ynz)
  rw [ord] at dv
  have mod : 4 ∣ r-1 := (Nat.pow_dvd_pow 2 (show 2 ≤ (i+1)+1 by omega)).trans dv
  refine ⟨r,rp,?_,mod,ord⟩
  obtain ⟨t,ht⟩ := level
  rw [ht,geom_chunks,pow_succ 2 i,geom_chunks]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_right
  rwa [geom,sum_range_succ,sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,add_comm,←idz]

/-- Distinct exact orders give an injection into any set containing the
prime receivers at the binary levels. -/
theorem binary_square_receiver_capacity {y h : ℕ} {R : Finset ℕ} (big : 1 < y) (odd : Odd y)
    (keep : ∀ r i : ℕ, r.Prime → r ∣ geom (y^2) h → 4 ∣ r-1 →
      orderOf (y:ZMod r) = 2^(i+2) → r ∈ R) : h.factorization 2 ≤ R.card := by
  classical
  let V := h.factorization 2
  have level (i : ℕ) (hi : i < V) : ∃ r ∈ R,orderOf (y:ZMod r) = 2^(i+2) := by
    have power : 2^(i+1) ∣ h :=
      (Nat.pow_dvd_pow 2 (show i+1 ≤ V by omega)).trans (Nat.ordProj_dvd _ _)
    obtain ⟨r,rp,gb,mod,ord⟩ := binary_square_prime big odd power
    exact ⟨r,keep r i rp gb mod ord,ord⟩
  let f : Fin V → R := fun i => ⟨(level i.val i.isLt).choose,(level i.val i.isLt).choose_spec.1⟩
  have inject : Function.Injective f := by
    intro i j eq
    have same := congrArg (fun r : R => orderOf (y:ZMod r.val)) eq
    have oi : orderOf (y:ZMod (f i).val) = 2^(i.val+2) := (level i.val i.isLt).choose_spec.2
    have oj : orderOf (y:ZMod (f j).val) = 2^(j.val+2) := (level j.val j.isLt).choose_spec.2
    apply Fin.ext
    have flat := Nat.pow_right_injective (by decide : 2 ≤ 2) (oi.symm.trans (same.trans oj))
    omega
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inject

/-- A decreasing 5-grid block cannot use a coefficient prime congruent
to 1 modulo 4, leaving only the decreasing support. -/
theorem five_reverse_binary_capacity {n m q : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (mem : q ∈ rising m n) (ne : q ≠ 2) :
    (lengthMultiple m n q).factorization 2 ≤ ((rising m n).filter (fun r => 4 ∣ r-1)).card := by
  let y := q^(n.factorization q+1)
  have big : 1 < y := one_lt_pow₀ (rising_prime mem).one_lt (by omega)
  have odd : Odd y := (Nat.Prime.odd_of_ne_two (rising_prime mem) ne).pow
  have sq : y^2 = (q^2)^(n.factorization q+1) := by simp [y,←pow_mul,Nat.mul_comm]
  apply binary_square_receiver_capacity big odd
  intro r i rp gb mod _
  have d : r ∣ alignedBlock 2 m n q := by
    change r ∣ geom ((q^2)^(n.factorization q+1)) (lengthMultiple m n q)
    rwa [←sq]
  have prod := d.trans (dvd_prod_of_mem (alignedBlock 2 m n) mem)
  have paid : r ∣ 26*alignedProduct 2 m n := dvd_mul_of_dvd_right prod _
  rw [(five_square_ratio hn hm H hit).2.2] at paid
  have free : ¬r ∣ 27 := by
    intro bad
    have rd : r ∣ 3 := rp.dvd_of_dvd_pow (show r ∣ 3^3 from bad)
    have eq := ((Nat.dvd_prime Nat.prime_three).mp rd).resolve_left rp.ne_one
    exact (by decide : ¬4 ∣ 3-1) (eq ▸ mod)
  exact mem_filter.mpr ⟨prime_in_powers rp ((rp.dvd_mul.mp paid).resolve_left free),mod⟩

end DivisorPilot.EulerRatio

-- FiveDeepSupport
namespace DivisorPilot.EulerRatio
open Finset ArithmeticFunction TwoAdic Separation

/-- A block has two different receivers at each exact order t^(a+1), ...,
t^v. All those receivers are 1 modulo t^(a+1) and none divides the base. -/
theorem paid_order_tail {t y h Q k n m : ℕ} (a : ℕ) (tp : t.Prime) (t2 : 2 < t)
    (big : t < y) (unit : t ∣ y^2-1) (pay : geom (y^2) h ∣ Q*powers k n m)
    (coeff : ∀ r, r.Prime → t ∣ r-1 → ¬r ∣ Q) :
    2*(h.factorization t-a) ≤
      ((rising n m).filter (fun r => t^(a+1) ∣ r-1 ∧ ¬r ∣ y)).card := by
  classical
  let _ : Fact t.Prime := ⟨tp⟩
  let R := (rising n m).filter (fun r => t^(a+1) ∣ r-1 ∧ ¬r ∣ y)
  let layer := fun j : ℕ => R.filter (fun r => orderOf (((y^2):ℕ):ZMod r) = t^(a+j+1))
  have count (j : ℕ) (hj : j < h.factorization t-a) : 2 ≤ (layer j).card := by
    let i := a+j
    let z := y^(t^i)
    have epos : 0 < t^i := pow_pos tp.pos _
    have zbig : t < z := big.trans_le (Nat.le_self_pow epos.ne' y)
    have zs : z^2 = (y^2)^(t^i) := by
      change (y^(t^i))^2 = _
      simp only [←pow_mul,Nat.mul_comm (t^i) 2]
    have zu : t ∣ z^2-1 := by
      rw [zs]
      have dv := Nat.pow_sub_one_dvd_pow_sub_one (y^2) (one_dvd (t^i))
      rw [pow_one] at dv
      exact unit.trans dv
    have dh : t^(i+1) ∣ h := (Nat.pow_dvd_pow t (show i+1 ≤ h.factorization t by
      dsimp [i]; omega)).trans (Nat.ordProj_dvd _ _)
    have zpay : geom (z^2) t ∣ Q*powers k n m := by
      obtain ⟨u,hu⟩ := dh
      rw [hu,geom_chunks,pow_succ t i,geom_chunks] at pay
      rw [zs]
      exact (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans pay)
    obtain ⟨r,s,ne,rr,ss⟩ := square_period_two_bases tp t2 zbig zu (dvd_refl t) zpay coeff
    have member (r : ℕ) (inc : r ∈ rising n m)
        (ord : orderOf ((z^2:ℕ):ZMod r) = t) (off : ¬r ∣ z) : r ∈ layer j := by
      have free : ¬r ∣ y := fun p => off (p.trans (dvd_pow_self y epos.ne'))
      rw [zs,Nat.cast_pow] at ord
      have notone : ¬(((y^2:ℕ):ZMod r)^(t^i)) = 1 := fun eq =>
        tp.ne_one (ord.symm.trans (orderOf_eq_one_iff.mpr eq))
      have full := pow_orderOf_eq_one ((((y^2:ℕ):ZMod r)^(t^i)))
      rw [ord] at full
      have exactOrder : orderOf (((y^2):ℕ):ZMod r) = t^(i+1) :=
        orderOf_eq_prime_pow notone (by rwa [pow_succ t i,pow_mul])
      let _ : Fact r.Prime := ⟨rising_prime inc⟩
      have nz : (((y^2):ℕ):ZMod r) ≠ 0 := fun h0 =>
        free ((rising_prime inc).dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).mp h0))
      have dv := ZMod.orderOf_dvd_card_sub_one nz
      rw [exactOrder] at dv
      have tail := (Nat.pow_dvd_pow t (show a+1 ≤ i+1 by dsimp [i]; omega)).trans dv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨inc,tail,free⟩,exactOrder⟩
    have sub : ({r,s}:Finset ℕ) ⊆ layer j := insert_subset (member r rr.1 rr.2.2.1 rr.2.2.2)
      (singleton_subset_iff.mpr (member s ss.1 ss.2.2.1 ss.2.2.2))
    simpa [ne] using card_le_card sub
  let J := range (h.factorization t-a)
  have disj : (J:Set ℕ).PairwiseDisjoint layer := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro r ri rj
    have eq := (mem_filter.mp ri).2.symm.trans (mem_filter.mp rj).2
    exact ne (Nat.add_left_cancel (Nat.add_right_cancel (Nat.pow_right_injective tp.two_le eq)))
  have sub : J.biUnion layer ⊆ R := by
    intro r hr
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp mem).1
  calc
    _ = ∑ _i ∈ J, 2 := by simp [J,Nat.mul_comm]
    _ ≤ ∑ i ∈ J,(layer i).card := sum_le_sum (fun _ hi => count _ (mem_range.mp hi))
    _ ≤ _ := (card_biUnion disj).symm.le.trans (card_le_card sub)

private def sourceRoot (n m q : ℕ) := if q = 5 then 5 else firstPower n m q

private def sourceLength (n m q : ℕ) := if q = 5 then n.factorization 5+1 else lengthMultiple n m q

private theorem source_fields {n m q : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (inc : q ∈ rising n m) :
    let y := sourceRoot n m q
    let h := sourceLength n m q
    q ∣ y ∧ 0 < h ∧ geom (y^2) h ∣ 27*powers 2 n m ∧
    positiveThreeReceipt n m q = (geom (y^2) h).factorization 3 ∧
    (q ≠ 3 → ¬3 ∣ y) := by
  have pay := (five_square_ratio hn hm H hit).2.1
  dsimp only [sourceRoot,sourceLength,positiveThreeReceipt]
  by_cases five : q = 5
  · subst q
    simp only [ite_true]
    exact ⟨dvd_refl 5,by omega,by rw [←pay]; exact dvd_mul_right _ _,rfl,fun _ => by decide⟩
  simp only [ite_eq_right five,first_on inc]
  have sq : (q^(m.factorization q+1))^2 = (q^2)^(m.factorization q+1) := by
    simp [←pow_mul,Nat.mul_comm]
  rw [sq]
  obtain ⟨v,eq⟩ := H.other q inc five
  have pos : 0 < lengthMultiple n m q := by
    rw [lengthMultiple,eq,Nat.mul_div_cancel_left _ (by omega)]; exact length_pos eq
  have db : alignedBlock 2 n m q ∣ otherBlocks 2 5 n m :=
    dvd_prod_of_mem _ (mem_erase.mpr ⟨five,inc⟩)
  refine ⟨dvd_pow_self q (by omega),pos,by rw [←pay]; exact dvd_mul_of_dvd_right db _,rfl,?_⟩
  exact fun ne d => ne (((Nat.dvd_prime (rising_prime inc)).mp
    (Nat.prime_three.dvd_of_dvd_pow d)).resolve_left (by decide : 3 ≠ 1)).symm

private theorem receipt_deep {n m q : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (inc : q ∈ (rising n m).erase 3) :
    positiveThreeReceipt n m q = (sourceLength n m q).factorization 3 ∧
    2*(positiveThreeReceipt n m q - 1) ≤
      (((rising n m).filter (fun r => 9 ∣ r-1)).erase q).card := by
  obtain ⟨ne,mem⟩ := mem_erase.mp inc
  obtain ⟨qh,pos,paid,recpt,nodiv⟩ := source_fields hn hm H hit mem
  let y := sourceRoot n m q
  let h := sourceLength n m q
  have cop := nodiv ne
  have big : 3 < y := by
    have qt := (rising_prime mem).two_le
    have nt : q ≠ 2 := fun e => (mem_rising.mp (five_reverse_two_thirteen hn hm H hit).1).not_ge
      (mem_rising.mp (e ▸ mem)).le
    have bound : q ≤ y := Nat.le_of_dvd (by
      simp only [y, sourceRoot,first_on mem]
      split <;> first | decide | exact pow_pos (rising_prime mem).pos _) qh
    omega
  have nz : (y:ZMod 3) ≠ 0 := fun z => cop ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have one : (y:ZMod 3)^2 = 1 := ZMod.pow_card_sub_one_eq_one nz
  have square : 1 < y^2 := one_lt_pow₀ (by omega : 1 < y) (by decide)
  have unit : 3 ∣ y^2-1 := (ZMod.natCast_eq_zero_iff _ 3).mp (by
    rw [Nat.cast_sub square.le,Nat.cast_pow,Nat.cast_one,one,sub_self])
  have eq : (geom (y^2) h).factorization 3 = h.factorization 3 := by
    simpa only [Nat.factorization_def _ Nat.prime_three] using
      Square27.geom_val_at_one Nat.prime_three (by decide) square pos unit
  have coeff (r : ℕ) (rp : r.Prime) (mod : 3 ∣ r-1) : ¬r ∣ 27 := by
    intro bad
    have rd := rp.dvd_of_dvd_pow (show r ∣ 3^3 from bad)
    have vr := ((Nat.dvd_prime Nat.prime_three).mp rd).resolve_left rp.ne_one
    exact (by decide : ¬3 ∣ 3-1) (vr ▸ mod)
  refine ⟨recpt.trans eq,?_⟩
  rw [recpt.trans eq]
  apply (paid_order_tail 1 Nat.prime_three (by decide) big unit paid coeff).trans
  apply card_le_card
  intro r hr
  obtain ⟨rs,mod,free⟩ := mem_filter.mp hr
  exact mem_erase.mpr ⟨fun e => free (e ▸ qh),mem_filter.mpr ⟨rs,mod⟩⟩

private theorem forced_period {n m q y d r : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (inc : q ∈ rising n m)
    (root : sourceRoot n m q = y) (period : d ∣ sourceLength n m q)
    (pr : r.Prime) (free : ¬r ∣ 27) (dv : r ∣ geom (y^2) d) : r ∈ rising n m := by
  obtain ⟨_,_,pay,_⟩ := source_fields hn hm H hit inc
  obtain ⟨u,hu⟩ := period
  rw [root,hu,geom_chunks] at pay
  exact prime_in_powers pr ((pr.dvd_mul.mp
    ((dvd_mul_of_dvd_left dv _).trans pay)).resolve_left free)

/-- The seven forced primes contain no residue 1 mod 9. -/
private def fixedSeven : Finset ℕ := {3,5,7,29,547,1093,16493}

private theorem limited_receipts {P : Finset ℕ} {f : ℕ → ℕ} (small : P.card ≤ 12)
    (fixed : fixedSeven ⊆ P) (cost : 27 ≤ ∑ q ∈ P.erase 3, f q)
    (cap : ∀ q ∈ P.erase 3, 2*(f q-1) ≤ ((P.filter (fun r => 9 ∣ r-1)).erase q).card)
    (five : 0 < f 5 → 31 ∈ P) (seven : 0 < f 7 → 43 ∈ P) :
    (P.filter (fun r => 9 ∣ r-1)).card = 5 ∧
    (∀ q ∈ P, q ∈ fixedSeven ∨ 9 ∣ q-1) ∧
    (∀ q ∈ P, 7 < q → f q = 3) := by
  let D := P.filter (fun r => 9 ∣ r-1)
  let T := P.erase 3
  have hd : D ⊆ P \ fixedSeven := by
    intro r hr
    obtain ⟨mem,mod⟩ := mem_filter.mp hr
    have cert : ∀ r ∈ fixedSeven, ¬9 ∣ r-1 := by decide
    exact mem_sdiff.mpr ⟨mem,fun z => cert r z mod⟩
  have sub : D ⊆ T := by
    intro r hr
    obtain ⟨mem,no⟩ := mem_sdiff.mp (hd hr)
    exact mem_erase.mpr ⟨fun e => no (e ▸ (by decide : 3 ∈ fixedSeven)),mem⟩
  have dsize : D.card ≤ 5 := by
    have h := card_le_card hd
    rw [card_sdiff_of_subset fixed,show fixedSeven.card = 7 by decide] at h
    omega
  have tc : T.card+1 = P.card := card_erase_add_one (fixed (by decide : 3 ∈ fixedSeven))
  change 27 ≤ ∑ q ∈ T, f q at cost
  change ∀ q ∈ T, 2*(f q-1) ≤ (D.erase q).card at cap
  have le (q : ℕ) (mem : q ∈ T) : 2*(f q-1) ≤ D.card := (cap q mem).trans card_erase_le
  have max3 (q : ℕ) (mem : q ∈ T) : f q ≤ 3 := by have := le q mem; omega
  have min4 : 4 ≤ D.card := by
    by_contra! bad
    have b := sum_le_card_nsmul T f 2 (fun q hq => by have := le q hq; omega)
    change (∑ q ∈ T, f q) ≤ T.card * 2 at b
    omega
  have m5 : 5 ∈ T := mem_erase.mpr ⟨by decide,fixed (by decide : 5 ∈ fixedSeven)⟩
  have m7 : 7 ∈ T := mem_erase.mpr ⟨by decide,fixed (by decide : 7 ∈ fixedSeven)⟩
  have full : D.card = 5 := by
    by_contra bad
    have hole : ∃ z ∈ T, z ∉ D ∧ f z = 0 := by
      by_cases z5 : f 5 = 0
      · exact ⟨5,m5,fun e => (by decide : ¬9 ∣ 5-1) (mem_filter.mp e).2,z5⟩
      by_cases z7 : f 7 = 0
      · exact ⟨7,m7,fun e => (by decide : ¬9 ∣ 7-1) (mem_filter.mp e).2,z7⟩
      let U := insert 31 (insert 43 fixedSeven)
      have up : U ⊆ P := insert_subset (five (by omega)) (insert_subset (seven (by omega)) fixed)
      have rest : D ⊆ P \ U := by
        intro r hr
        obtain ⟨mem,mod⟩ := mem_filter.mp hr
        have cert : ∀ r ∈ U, ¬9 ∣ r-1 := by decide
        exact mem_sdiff.mpr ⟨mem,fun z => cert r z mod⟩
      have h := card_le_card rest
      rw [card_sdiff_of_subset up,show U.card = 9 by decide] at h
      omega
    obtain ⟨z,zt,zd,zero⟩ := hole
    let V := T.erase z
    have ds : D ⊆ V := fun r hr => mem_erase.mpr ⟨fun e => zd (e ▸ hr),sub hr⟩
    have vc : V.card+1 = T.card := card_erase_add_one zt
    have n1 : (∑ q ∈ D, f q) ≤ D.card * 2 := by
      apply sum_le_card_nsmul D f 2
      intro q hq
      have := cap q (sub hq)
      have er := card_erase_add_one hq
      omega
    have n2 : (∑ q ∈ V \ D, f q) ≤ (V \ D).card * 3 :=
      sum_le_card_nsmul _ f 3 (fun q hq => max3 q (mem_erase.mp (mem_sdiff.mp hq).1).2)
    have split := sum_sdiff (f:=f) ds
    have vs := card_sdiff_add_card_eq_card ds
    rw [←add_sum_erase _ _ zt,zero,zero_add] at cost
    change 27 ≤ ∑ q ∈ V, f q at cost
    omega
  have all : P \ fixedSeven = D := by
    symm
    apply eq_of_subset_of_card_le hd
    rw [card_sdiff_of_subset fixed,show fixedSeven.card = 7 by decide]
    omega
  have outside (q : ℕ) (mem : q ∈ P) : q ∈ fixedSeven ∨ 9 ∣ q-1 := by
    by_cases h : q ∈ fixedSeven
    · exact Or.inl h
    have belongs : q ∈ D := all ▸ (mem_sdiff.mpr ⟨mem,h⟩ : q ∈ P \ fixedSeven)
    exact Or.inr (mem_filter.mp belongs).2
  have zero5 : f 5 = 0 := by
    by_contra! bad
    exact (by decide : ¬ (31 ∈ fixedSeven ∨ 9 ∣ 31-1)) (outside 31 (five (by omega)))
  have zero7 : f 7 = 0 := by
    by_contra! bad
    exact (by decide : ¬ (43 ∈ fixedSeven ∨ 9 ∣ 43-1)) (outside 43 (seven (by omega)))
  let V := (T.erase 5).erase 7
  have sevenIn : 7 ∈ T.erase 5 := mem_erase.mpr ⟨by decide,m7⟩
  have vc : V.card+1 = (T.erase 5).card := card_erase_add_one sevenIn
  have ec := card_erase_add_one m5
  rw [←add_sum_erase _ _ m5,zero5,zero_add,←add_sum_erase _ _ sevenIn,zero7,zero_add] at cost
  change 27 ≤ ∑ q ∈ V, f q at cost
  have ub : ∀ q ∈ V, f q ≤ 3 := fun q hq => max3 q (mem_erase.mp (mem_erase.mp hq).2).2
  have same : (∑ q ∈ V, f q) = ∑ _q ∈ V, (3:ℕ) := by
    apply le_antisymm (sum_le_sum ub)
    rw [sum_const,smul_eq_mul]
    omega
  refine ⟨full,outside,?_⟩
  intro q mem large
  exact (sum_eq_sum_iff_of_le ub).mp same q (mem_erase.mpr ⟨by omega,
    mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem⟩⟩⟩)

private theorem fixed_from_small {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (b3 : 3 ∈ rising n m)
    (small : (rising n m).card ≤ 12) : fixedSeven ⊆ rising n m := by
  let P := rising n m
  let R := P.filter (fun r => 3 ∣ r-1)
  have cap := (five_positive_three_support hn hm H hit b3).1
  change 2*(3+2*(n.factorization 3-m.factorization 3)) ≤ (P.card-2)*R.card at cap
  change P.card ≤ 12 at small
  have fp := (five_four_changes hn hm H hit (t:=3) (by decide)).2
  norm_num at fp
  have rt : sourceRoot n m 3 = 9 := by simpa [sourceRoot] using fp
  rw [first_on b3] at fp
  have u2 := Nat.pow_right_injective (by decide : 2 ≤ 3)
      (show 3^(m.factorization 3+1) = 3^2 from fp)
  have b7 := (five_square_partition hn hm H hit).1
  have slack (S : Finset ℕ) (sub : S ⊆ P) (bad : ∀ r ∈ S, ¬3 ∣ r-1) :
      2*(3+2*(n.factorization 3-m.factorization 3)) ≤ 10*(12-S.card) := by
    have miss : R ⊆ P \ S := fun r hr => mem_sdiff.mpr
      ⟨(mem_filter.mp hr).1,fun a => bad r a (mem_filter.mp hr).2⟩
    have rc := card_le_card miss
    rw [card_sdiff_of_subset sub] at rc
    exact cap.trans (Nat.mul_le_mul (by omega) (by omega))
  have short : lengthMultiple n m 3 = 7 := by
    by_contra not7
    have len := ((five_positive_three_eleven hn hm H hit b3).2.2 not7).1
    have odd := (five_positive_three_length_debt hn hm H hit b3).2.2.1
    obtain ⟨h,lh⟩ := H.other 3 b3 (by decide)
    have eq : lengthMultiple n m 3 = h := by
      rw [lengthMultiple,lh,Nat.mul_div_cancel_left _ (by omega)]
    rw [u2] at lh
    have base := slack {3,5} (insert_subset b3 (singleton_subset_iff.mpr H.rises)) (by decide)
    rw [show ({3,5}:Finset ℕ).card = 2 by decide] at base
    have only : lengthMultiple n m 3 = 11 := by omega
    have per : 11 ∣ sourceLength n m 3 := by simp [sourceLength,only]
    have more : ({23,3851}:Finset ℕ) ⊆ P := by
      intro r hr
      apply forced_period hn hm H hit b3 rt per
      · fin_cases hr <;> norm_num
      · fin_cases hr <;> decide
      · fin_cases hr <;> decide +kernel
    have low := slack {3,5,23,3851} (insert_subset b3 (insert_subset H.rises more)) (by decide)
    rw [show ({3,5,23,3851}:Finset ℕ).card = 4 by decide] at low
    omega
  have per : 7 ∣ sourceLength n m 3 := by simp [sourceLength,short]
  have more : ({29,547,1093,16493}:Finset ℕ) ⊆ P := by
    intro r hr
    apply forced_period hn hm H hit b3 rt per
    · fin_cases hr <;> norm_num
    · fin_cases hr <;> decide
    · fin_cases hr <;> decide +kernel
  exact insert_subset b3 (insert_subset H.rises (insert_subset b7 more))

/-- With 3 increasing, at least thirteen primes increase even when arbitrarily
many primes divide both inputs. No bound on the number of decreasing primes. -/
theorem five_three_thirteen_increasing {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (b3 : 3 ∈ rising n m) :
    13 ≤ (rising n m).card := by
  by_contra! small
  let P := rising n m
  have fixed := fixed_from_small hn hm H hit b3 (by omega)
  have cap := fun q (inc : q ∈ (rising n m).erase 3) => (receipt_deep hn hm H hit inc).2
  have cost := (five_positive_three_length_debt hn hm H hit b3).2.1
  rw [←positive_three_sum hn hm H hit b3] at cost
  have powDvd (q a : ℕ) (inc : q ∈ P) (ne : q ≠ 3) (le : a ≤ positiveThreeReceipt n m q) :
      3^a ∣ sourceLength n m q := by
    rw [(receipt_deep hn hm H hit (mem_erase.mpr ⟨ne,inc⟩)).1] at le
    exact (Nat.pow_dvd_pow 3 le).trans (Nat.ordProj_dvd _ _)
  have five (c : 0 < positiveThreeReceipt n m 5) : 31 ∈ P :=
    forced_period hn hm H hit H.rises (show sourceRoot n m 5 = 5 by simp [sourceRoot])
      (powDvd 5 1 H.rises (by decide) c) (by decide) (by decide) (by decide)
  have b7 := (five_square_partition hn hm H hit).1
  have root7 : sourceRoot n m 7 = 7 := by
    simpa [sourceRoot] using (five_four_changes hn hm H hit (t:=7) (by decide)).2
  have seven (c : 0 < positiveThreeReceipt n m 7) : 43 ∈ P :=
    forced_period hn hm H hit b7 root7 (powDvd 7 1 b7 (by decide) c)
      (by decide) (by decide) (by decide)
  obtain ⟨size,outside,saturated⟩ :=
      limited_receipts (by dsimp [P]; omega : P.card ≤ 12) fixed cost cap five seven
  have window := (five_fresh_windows hn hm H hit).2.resolve_left (fun other =>
    (mem_rising.mp b3).not_ge (mem_rising.mp other.2.1).le)
  obtain ⟨q,inc,lo,hi,fresh⟩ := window.2.2.1
  have rt : sourceRoot n m q = q := by simp [sourceRoot,show q ≠ 5 by omega,fresh]
  have dv := powDvd q 3 inc (by omega) (saturated q inc (by omega)).ge
  have cert : ∀ x ∈ range 62, 13 < x → x.Prime → (x ∈ fixedSeven ∨ 9 ∣ x-1) →
      x = 19 ∨ x = 29 ∨ x = 37 := by decide +kernel
  rcases cert q (mem_range.mpr (by omega)) lo (rising_prime inc) (outside q inc) with eq|eq|eq
  · subst q
    let U : Finset ℕ := {19,127,199,487,523,29989}
    have members : U ⊆ P.filter (fun r => 9 ∣ r-1) := by
      have tail : ({127,199,487,523,29989}:Finset ℕ) ⊆ P := by
        intro r hr
        apply forced_period hn hm H hit inc rt dv
        · fin_cases hr <;> norm_num
        · fin_cases hr <;> decide
        · fin_cases hr <;> decide +kernel
      have inp : U ⊆ P := insert_subset inc tail
      have mod : ∀ r ∈ U, 9 ∣ r-1 := by decide
      exact fun r hr => mem_filter.mpr ⟨inp hr,mod r hr⟩
    have tooMany := card_le_card members
    rw [show U.card = 6 by decide,size] at tooMany
    omega
  · subst q
    have up : 13 ∈ P := forced_period hn hm H hit inc rt dv
        (by decide) (by decide) (by decide +kernel)
    exact (mem_rising.mp up).not_ge (mem_rising.mp (five_square_partition hn hm H hit).2.2.1).le
  · subst q
    have up : 31 ∈ P := forced_period hn hm H hit inc rt dv
        (by decide) (by decide) (by decide +kernel)
    exact (by decide : ¬(31 ∈ fixedSeven ∨ 9 ∣ 31-1)) (outside 31 up)

private theorem five_fresh_contains_seventeen {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (b11 : 11 ∈ rising m n)
    (size : (reverseFresh n m).card = 5)
    (ids : ({19,73}:Finset ℕ) ⊆ reverseFresh n m) : 17 ∈ reverseFresh n m := by
  by_contra missing
  let S := reverseFresh n m
  let E := S \ {19,73}
  have bound := (five_reverse_fresh_mass hn hm H hit).2 b11
  have ec : E.card = 3 := by
    rw [show E = reverseFresh n m \ {19,73} from rfl,card_sdiff_of_subset ids,size]
    decide
  have large (q : ℕ) (hq : q ∈ E) (ne : q ≠ 23) : 29 ≤ q := by
    obtain ⟨mem,other⟩ := mem_sdiff.mp hq
    have pr := rising_prime (mem_filter.mp mem).1
    have lo := (mem_filter.mp mem).2.1
    have nt : q ≠ 17 := fun e => missing (e ▸ mem)
    have no : q ≠ 19 := fun e => other (e ▸ (by decide : 19 ∈ ({19,73}:Finset ℕ)))
    have cert : ∀ r ∈ range 29, 17 ≤ r → r.Prime → r = 17 ∨ r = 19 ∨ r = 23 := by decide
    by_contra! lt
    rcases cert q (mem_range.mpr lt) lo pr with e|e|e <;> contradiction
  have rest : mass 2 E id ≤ 1/23^2 + 2/29^2 := by
    by_cases h : 23 ∈ E
    · have c : (E.erase 23).card = 2 := by have := card_erase_add_one h; omega
      have up := square_mass_card (by decide : 0 < 29) (s:=E.erase 23)
        (fun q m => large q (mem_erase.mp m).2 (mem_erase.mp m).1)
      rw [c] at up
      unfold mass at up ⊢
      rw [←add_sum_erase E _ h]
      norm_num at up ⊢
      linarith
    · have up := square_mass_card (by decide : 0 < 29) (s:=E)
        (fun q m => large q m (fun e => h (e ▸ m)))
      rw [ec] at up
      norm_num at up ⊢
      linarith
  have split : mass 2 (reverseFresh n m) id = mass 2 E id + (1/19^2 + 1/73^2) := by
    unfold mass
    simp only [id_eq]
    rw [←sum_sdiff (f:=fun i : ℕ => 1/(i:ℚ)^2) ids]
    norm_num [E,S]
  rw [split] at bound
  linarith only [bound,rest]

private theorem reverse_period_forces {n m q y d r : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (inc : q ∈ rising m n)
    (root : firstPower m n q = y) (period : d ∣ lengthMultiple m n q)
    (pr : r.Prime) (free : ¬r ∣ 27) (dv : r ∣ geom (y^2) d) : r ∈ rising m n := by
  have da : r ∣ alignedBlock 2 m n q := by
    have sq : (q^2)^(n.factorization q+1) = y^2 := by
      rw [←root,first_on inc,←pow_mul,←pow_mul,Nat.mul_comm 2]
    obtain ⟨k,hk⟩ := period
    change r ∣ geom ((q^2)^(n.factorization q+1)) (lengthMultiple m n q)
    rw [sq,hk,geom_chunks]
    exact dvd_mul_of_dvd_left dv _
  have all : r ∣ 26*alignedProduct 2 m n := dvd_mul_of_dvd_right
    (da.trans (dvd_prod_of_mem _ inc)) _
  rw [(five_square_ratio hn hm H hit).2.2] at all
  exact prime_in_powers pr ((pr.dvd_mul.mp all).resolve_left free)

private theorem short_binary {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (b11 : 11 ∈ rising m n)
    (small : (rising m n).card ≤ 8) :
    ({19,73}:Finset ℕ) ⊆ rising m n := by
  let N := rising m n
  let R := N.filter (fun r => 4 ∣ r-1)
  obtain ⟨_,b2,_,_⟩ := five_square_partition hn hm H hit
  have fp : firstPower m n 2 = 8 := by
    rw [first_swap]
    simpa using (five_four_changes hn hm H hit (t:=2) (by decide)).2
  obtain ⟨low,odd,sum,_⟩ := five_reverse_two_cost hn hm H hit
  obtain ⟨h,len⟩ := H.reverse 2 b2
  have eq : lengthMultiple m n 2 = h := by
    rw [lengthMultiple,len,Nat.mul_div_cancel_left _ (by omega)]
  rw [low] at sum len
  have budget (A : Finset ℕ) (sub : A ⊆ N) (bad : ∀ r ∈ A, ¬4 ∣ r-1) :
      6*(h-1) ≤ 1 + 7*(8-A.card) := by
    have cap := sum_le_card_nsmul (N.erase 2) (fun q => (lengthMultiple m n q).factorization 2)
      R.card (fun _ m => five_reverse_binary_capacity hn hm H hit
          (mem_erase.mp m).2 (mem_erase.mp m).1)
    rw [smul_eq_mul] at cap
    have miss : R ⊆ N \ A := fun r hr => mem_sdiff.mpr
      ⟨(mem_filter.mp hr).1,fun a => bad r a (mem_filter.mp hr).2⟩
    have rc := card_le_card miss
    rw [card_sdiff_of_subset sub] at rc
    have n8 : N.card ≤ 8 := small
    have tc : (N.erase 2).card+1 = N.card := card_erase_add_one b2
    have up := cap.trans (Nat.mul_le_mul (show (N.erase 2).card ≤ 7 by omega)
      (show R.card ≤ 8-A.card by omega))
    change 1 + (∑ q ∈ N.erase 2, (lengthMultiple m n q).factorization 2) =
        2*(m.factorization 2-2) at sum
    omega
  have bound := budget {2,11} (insert_subset b2 (singleton_subset_iff.mpr b11)) (by decide)
  rw [show ({2,11}:Finset ℕ).card = 2 by decide] at bound
  have no5 : h ≠ 5 := by
    intro e
    have hd : 5 ∣ lengthMultiple m n 2 := by rw [eq,e]
    have set : ({31,151,331}:Finset ℕ) ⊆ N := by
      intro r hr
      apply reverse_period_forces hn hm H hit b2 fp hd
      · fin_cases hr <;> norm_num
      · fin_cases hr <;> decide
      · fin_cases hr <;> decide +kernel
    have b := budget {2,11,31,151,331} (insert_subset b2 (insert_subset b11 set)) (by decide)
    rw [show ({2,11,31,151,331}:Finset ℕ).card = 5 by decide] at b
    omega
  have no7 : h ≠ 7 := by
    intro e
    have hd : 7 ∣ lengthMultiple m n 2 := by rw [eq,e]
    have b7 : 7 ∈ N := reverse_period_forces hn hm H hit b2 fp hd
        (by decide) (by decide) (by decide)
    exact (mem_rising.mp b7).not_ge (mem_rising.mp (five_square_partition hn hm H hit).1).le
  have min := (aligned_length_floor b2 (H.reverse 2 b2)).1
  have ht : lengthMultiple m n 2 = 3 := by omega
  have hd : 3 ∣ lengthMultiple m n 2 := ht.symm ▸ dvd_refl 3
  intro r hr
  apply reverse_period_forces hn hm H hit b2 fp hd
  · fin_cases hr <;> norm_num
  · fin_cases hr <;> decide
  · fin_cases hr <;> decide +kernel

private def sixReverse : Finset ℕ := {2,11,13,17,19,73}

set_option maxHeartbeats 1600000 in
private theorem two_slots_impossible {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m)
    (small : (rising m n).card ≤ 8) (sub : sixReverse ⊆ rising m n)
    (roots : ∀ q ∈ rising m n, q ≠ 2 → firstPower m n q = q) : False := by
  let N := rising m n
  let E := N \ sixReverse
  let f := fun q => (lengthMultiple m n q).factorization 2
  have size : E.card ≤ 2 := by
    change (rising m n \ sixReverse).card ≤ 2
    rw [card_sdiff_of_subset sub,show sixReverse.card = 6 by decide]
    omega
  have force {q a r : ℕ} (mem : q ∈ N) (odd : q ≠ 2) (le : a ≤ f q)
      (pr : r.Prime) (free : ¬r ∣ 27) (dv : r ∣ geom (q^2) (2^a)) : r ∈ N :=
    reverse_period_forces hn hm H hit mem (roots q mem odd)
      ((Nat.pow_dvd_pow 2 le).trans (Nat.ordProj_dvd _ _)) pr free dv
  have forceOut {q a r : ℕ} (mem : q ∈ N) (odd : q ≠ 2) (le : a ≤ f q)
      (pr : r.Prime) (free : ¬r ∣ 27) (dv : r ∣ geom (q^2) (2^a)) (out : r ∉ sixReverse) : r ∈ E :=
    mem_sdiff.mpr ⟨force mem odd le pr free dv,out⟩
  have miss5 : 5 ∉ N := fun h => (mem_rising.mp H.rises).not_ge (mem_rising.mp h).le
  have zero : ∀ q ∈ ({13,17,73}:Finset ℕ), f q = 0 := by
    intro q hq
    have mem : q ∈ N := sub (by fin_cases hq <;> decide)
    by_contra! bad
    apply miss5
    apply force mem (by fin_cases hq <;> decide) (show 1 ≤ f q by omega) (by decide) (by decide)
    fin_cases hq <;> decide
  have n11 : 11 ∈ N := sub (by decide : 11 ∈ sixReverse)
  have n19 : 19 ∈ N := sub (by decide : 19 ∈ sixReverse)
  have charge11 (a : 0 < f 11) : 61 ∈ E :=
    forceOut n11 (by decide)
        (show 1 ≤ f 11 from a) (by norm_num) (by decide) (by decide) (by decide)
  have charge19 (a : 0 < f 19) : 181 ∈ E :=
    forceOut n19 (by decide)
        (show 1 ≤ f 19 from a) (by norm_num) (by decide) (by decide) (by decide)
  have notThree {U : Finset ℕ} (uc : U.card = 3) (us : U ⊆ E) : False := by
    have := card_le_card us
    omega
  have l11 : f 11 ≤ 2 := by
    by_contra! high
    apply notThree (U:={61,7321,6304673}) (by decide)
    intro r hr
    apply forceOut n11 (by decide) (show 3 ≤ f 11 by omega)
    · fin_cases hr <;> norm_num
    · fin_cases hr <;> decide
    · fin_cases hr <;> decide +kernel
    · fin_cases hr <;> decide
  have l19 : f 19 ≤ 2 := by
    by_contra! high
    apply notThree (U:={181,3833,15073}) (by decide)
    intro r hr
    apply forceOut n19 (by decide) (show 3 ≤ f 19 by omega)
    · fin_cases hr <;> norm_num
    · fin_cases hr <;> decide
    · fin_cases hr <;> decide +kernel
    · fin_cases hr <;> decide
  have l61 (a : 61 ∈ E) : f 61 ≤ 1 := by
    by_contra! high
    apply notThree (U:={61,1861,6922921}) (by decide)
    refine insert_subset a ?_
    intro r hr
    apply forceOut (mem_sdiff.mp a).1 (by decide) (show 2 ≤ f 61 by omega)
    · fin_cases hr <;> norm_num
    · fin_cases hr <;> decide
    · fin_cases hr <;> decide +kernel
    · fin_cases hr <;> decide
  have l181 (a : 181 ∈ E) : f 181 ≤ 1 := by
    by_contra! high
    apply notThree (U:={181,16381,1777}) (by decide)
    refine insert_subset a ?_
    intro r hr
    apply forceOut (mem_sdiff.mp a).1 (by decide) (show 2 ≤ f 181 by omega)
    · fin_cases hr <;> norm_num
    · fin_cases hr <;> decide
    · fin_cases hr <;> decide +kernel
    · fin_cases hr <;> decide
  have cap (q : ℕ) (h : q ∈ E) : f q ≤ 5 := by
    have ne : q ≠ 2 := fun e => (mem_sdiff.mp h).2 (e ▸ (by decide : 2 ∈ sixReverse))
    apply (five_reverse_binary_capacity hn hm H hit (mem_sdiff.mp h).1 ne).trans
    let U : Finset ℕ := {2,11,19}
    have u : U ⊆ rising m n := (show U ⊆ sixReverse by decide).trans sub
    have no : ∀ r ∈ U, ¬4 ∣ r-1 := by decide
    have rest : ((rising m n).filter (fun r => 4 ∣ r-1)) ⊆ rising m n \ U :=
      fun r hr => mem_sdiff.mpr ⟨(mem_filter.mp hr).1,fun hr' => no r hr' (mem_filter.mp hr).2⟩
    apply (card_le_card rest).trans
    rw [card_sdiff_of_subset u,show U.card = 3 by decide]
    omega
  have localCap (q : ℕ) (h : q ∈ E) :
      f q + (if q = 61 then f 11 else 0) + (if q = 181 then f 19 else 0) ≤ 5 := by
    by_cases x : q = 61
    · subst q; have := l61 h; simp; omega
    by_cases z : q = 181
    · subst q; have := l181 h; simp; omega
    simpa [x,z] using cap q h
  have total := sum_le_sum localCap
  have c11 : (if 61 ∈ E then f 11 else 0) = f 11 := by
    split
    · rfl
    · by_contra! bad; exact ‹61 ∉ E› (charge11 (by omega))
  have c19 : (if 181 ∈ E then f 19 else 0) = f 19 := by
    split
    · rfl
    · by_contra! bad; exact ‹181 ∉ E› (charge19 (by omega))
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',
      sum_ite_eq',sum_const,smul_eq_mul,c11,c19] at total
  have whole : 11 ≤ ∑ q ∈ N.erase 2, f q := (five_reverse_two_cost hn hm H hit).2.2.2
  let A : Finset ℕ := {11,13,17,19,73}
  have asub : A ⊆ N.erase 2 := by
    intro x hx
    exact mem_erase.mpr ⟨by fin_cases hx <;> decide,sub (mem_insert_of_mem hx)⟩
  have rest : N.erase 2 \ A = E := by
    ext x
    simp only [E,sixReverse,A,mem_sdiff,mem_erase,mem_insert,mem_singleton]
    simp only [not_or, and_assoc, and_left_comm, and_comm]
  rw [←sum_sdiff (f:=f) asub,rest] at whole
  have ca : (∑ q ∈ A, f q) = f 11+f 19 := by
    simp [A,zero 13 (by decide),zero 17 (by decide),zero 73 (by decide)]
  rw [ca] at whole
  omega

/-- In the second layout even five or more fresh decreasing primes beyond
13 require at least nine decreasing primes in all. -/
theorem five_reverse_nine_of_many {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m)
    (b11 : 11 ∈ rising m n) (many : 5 ≤ (reverseFresh n m).card) :
    9 ≤ (rising m n).card := by
  by_contra! few
  have small : (rising m n).card ≤ 8 := by omega
  let A : Finset ℕ := {2,11,13}
  let S := reverseFresh n m
  obtain ⟨_,b2,b13,_⟩ := five_square_partition hn hm H hit
  have head : A ⊆ rising m n := insert_subset b2 (insert_subset b11 (singleton_subset_iff.mpr b13))
  have fs : S ⊆ rising m n := filter_subset _ _
  have disj : Disjoint A S := by
    refine disjoint_left.mpr fun q ha hs => ?_
    have big := (mem_filter.mp hs).2.1
    simp only [A,mem_insert,mem_singleton] at ha
    omega
  have sub := union_subset head fs
  have ac : (A ∪ S).card = 3+S.card := by rw [card_union_of_disjoint disj,show A.card = 3 by decide]
  have less := card_le_card sub
  change 5 ≤ S.card at many
  have size : S.card = 5 := by omega
  have all := eq_of_subset_of_card_le sub (by omega)
  have forced := short_binary hn hm H hit b11 small
  have ids : ({19,73}:Finset ℕ) ⊆ S := by
    intro q h
    have mem : q ∈ A ∪ S := all.symm ▸ forced h
    exact (mem_union.mp mem).resolve_left (by fin_cases h <;> decide)
  have s17 := five_fresh_contains_seventeen hn hm H hit b11 size ids
  have fixed : sixReverse ⊆ rising m n :=
    insert_subset b2 (insert_subset b11 (insert_subset b13 (insert_subset (fs s17) forced)))
  apply two_slots_impossible hn hm H hit small fixed
  intro q mem ne
  have inU : q ∈ A ∪ S := all.symm ▸ mem
  rcases mem_union.mp inU with a|s
  · simp only [A,mem_insert,mem_singleton] at a
    rcases a with e|e|e
    · contradiction
    · subst q
      rw [first_swap]
      simpa using (five_four_changes hn hm H hit (t:=11) (by decide)).2
    · subst q
      rw [first_on mem,(five_new_thirteen hn hm H hit).2]
      decide
  · simp [first_on mem,(mem_filter.mp s).2.2]

/-- Nine decreasing primes in the second layout, and eleven when there are
exactly four new ones beyond 13. Neither bound relies on the positive count. -/
theorem five_three_reverse_nine_eleven {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (b3 : 3 ∈ rising n m) :
    9 ≤ (rising m n).card ∧ ((reverseFresh n m).card = 4 → 11 ≤ (rising m n).card) := by
  obtain ⟨_,b2,b13,layouts⟩ := five_square_partition hn hm H hit
  have b11 := (layouts.resolve_right fun other =>
    (mem_rising.mp b3).not_ge (mem_rising.mp other.2).le).2
  have newSub : reverseFresh n m ⊆ rising m n := filter_subset _ _
  have critical (four : (reverseFresh n m).card = 4) : 11 ≤ (rising m n).card := by
    obtain ⟨ids,_⟩ := five_four_fresh_identities hn hm H hit b11 four
    rw [ids] at newSub
    simp only [insert_subset_iff, singleton_subset_iff] at newSub
    obtain ⟨b17,b19,b31,b43⟩ := newSub
    obtain ⟨_,_,b23,_⟩ := five_four_fresh_lengths hn hm H hit b11 four
    obtain ⟨b61,_⟩ := five_four_fresh_twenty_three hn hm H hit b11 four
    obtain ⟨u,hu,un,_⟩ := five_four_fresh_another_small_shared hn hm H hit b11 four
    obtain ⟨v,vn,lv,ne,_⟩ := five_four_fresh_extra_shared hn hm H hit b11 four
    let K : Finset ℕ := {2,11,13,17,19,23,31,43,61}
    have ks : K ⊆ rising m n := by
      simp only [K,insert_subset_iff,singleton_subset_iff]
      exact ⟨b2,b11,b13,b17,b19,b23,b31,b43,b61⟩
    simp only [mem_insert,mem_singleton] at hu
    have fu : u ∉ K := by simp only [K,mem_insert,mem_singleton]; omega
    have fv : v ∉ insert u K := by simp only [K,mem_insert,mem_singleton]; omega
    have count := card_le_card (insert_subset vn (insert_subset un ks))
    rwa [card_insert_of_notMem fv,card_insert_of_notMem fu,show K.card = 9 by decide] at count
  refine ⟨?_,critical⟩
  by_cases four : (reverseFresh n m).card = 4
  · have := critical four
    omega
  · have count := (five_reverse_fresh_count hn hm H hit).2 b11
    exact five_reverse_nine_of_many hn hm H hit b11 (by omega)

/-- The same hypotheses as the published 19/22 bounds, without any bound
on the number, size or exponents of other primes. -/
theorem five_three_changed_twenty_two {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (hit : F 2 n = F 2 m) (b3 : 3 ∈ rising n m) :
    22 ≤ (changed n m).card ∧ ((reverseFresh n m).card = 4 → 24 ≤ (changed n m).card) := by
  have pos := five_three_thirteen_increasing hn hm H hit b3
  obtain ⟨rev,critical⟩ := five_three_reverse_nine_eleven hn hm H hit b3
  have separate : Disjoint (rising n m) (rising m n) :=
    disjoint_left.mpr fun _ a b => (mem_rising.mp a).not_ge (mem_rising.mp b).le
  rw [changed,card_union_of_disjoint separate]
  exact ⟨by omega,fun four => by have := critical four; omega⟩

theorem five_three_deep_separation {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (H : OneException 5 n m) (b3 : 3 ∈ rising n m)
    (small : (changed n m).card ≤ 21 ∨ ((reverseFresh n m).card = 4 ∧ (changed n m).card ≤ 23)) :
    F 2 n ≠ F 2 m := by
  intro hit
  obtain ⟨base,four⟩ := five_three_changed_twenty_two hn hm H hit b3
  rcases small with h | ⟨s,h⟩
  · omega
  · have := four s
    omega

end DivisorPilot.EulerRatio

open DivisorPilot.EulerRatio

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
  have H : OneException 5 n m :=
    ⟨le_rfl, mem_rising.mpr up5, old5, odd5, up, down⟩
  have b3 : 3 ∈ rising n m := mem_rising.mpr up3
  have layouts := (five_square_partition hn hm H hit).2.2.2
  have b11 := (layouts.resolve_right fun other ↦ up3.not_ge (mem_rising.mp other.2).le).2
  have size := (five_reverse_fresh_count hn hm H hit).2 b11
  have inc := five_three_thirteen_increasing hn hm H hit b3
  obtain ⟨dec, dec4⟩ := five_three_reverse_nine_eleven hn hm H hit b3
  obtain ⟨total, total4⟩ := five_three_changed_twenty_two hn hm H hit b3
  exact ⟨inc, dec, total, size, fun h ↦ ⟨dec4 h, total4 h⟩⟩

end A001157
