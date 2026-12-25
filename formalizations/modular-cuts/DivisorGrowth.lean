import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# A divisor bound for the multiplicity of the lower construction

For each fixed natural power r the r-th power of the number of divisors is
at most a constant times n. All estimates are over the natural numbers.
-/

namespace DivisorGrowth

open Finset

/-- Only primes smaller than 2^r need a constant in the local estimate. -/
private theorem localBound (r e p : ℕ) (hp : 2 ≤ p) :
    (e + 1)^r ≤ (if p < 2^r then (r+1)^r else 1) * p^e := by
  by_cases h : p < 2^r
  · rw [if_pos h]
    let k := e / (r+1)
    have hk : k*r ≤ e := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right k (Nat.le_succ r)).trans (Nat.mul_div_le e (r+1))
    have he : e + 1 ≤ (r+1)*2^k := by
      calc
        e + 1 ≤ (r+1)*(k+1) := by
          rw [Nat.mul_add, Nat.mul_one]
          have hd : (r+1)*k + e%(r+1) = e := Nat.div_add_mod e (r+1)
          have hm : e%(r+1) < r+1 := Nat.mod_lt e (Nat.succ_pos r)
          omega
        _ ≤ _ := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
    calc
      (e+1)^r ≤ ((r+1)*2^k)^r := Nat.pow_le_pow_left he r
      _ = (r+1)^r * 2^(k*r) := by rw [mul_pow, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
        (Nat.pow_le_pow_left hp e))
  · rw [if_neg h, one_mul]
    calc
      (e+1)^r ≤ (2^e)^r := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2^r)^e := pow_right_comm 2 e r
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) e

/-- The constant is independent of n, including for r = 0 and n = 1. -/
theorem bound (r : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card ^ r ≤ C * n := by
  refine ⟨((r+1)^r)^(2^r), ?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn.ne'
  have hcard : (n.primeFactors.filter (fun p => p < 2^r)).card ≤ 2^r := by
    have hs : n.primeFactors.filter (fun p => p < 2^r) ⊆ range (2^r) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hs
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < 2^r then (r+1)^r else 1) * p ^ n.factorization p :=
      prod_le_prod' fun p hp => localBound r _ p (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := by
      rw [prod_mul_distrib, hprod,
        ← prod_filter (fun p : ℕ => p < 2^r) (fun _ => (r+1)^r), prod_const]
      exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos r)) hcard)

end DivisorGrowth
#print axioms DivisorGrowth.bound
