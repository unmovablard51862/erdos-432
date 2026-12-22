module

public import CoprimeSums.Retention
public import Mathlib.Data.Nat.Choose.Factorization

/-!
# A supply of small primes

The central binomial coefficient gives a lower bound for the number
of primes up to a power of two. For the collision count we also need
the elementary bound on distinct prime factors of a nonzero difference.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Upper

private theorem lower_binom {n : ℕ} (h : 4 ≤ n) :
    2^n ≤ n.centralBinom := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^n)
  rw [← mul_pow]
  exact (Nat.four_pow_lt_mul_centralBinom n h).le.trans
    (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

private theorem upper_binom {n : ℕ} (h : 0 < n) :
    n.centralBinom ≤ (2*n)^(Nat.primesLE (2*n)).card := by
  have hsub : Nat.primesLE (2*n) ⊆ range (2*n+1) :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
  have he : (∏ p ∈ Nat.primesLE (2*n), p ^ n.centralBinom.factorization p) = n.centralBinom := by
    apply Eq.trans _ (Nat.prod_pow_factorization_centralBinom n)
    apply prod_subset hsub
    intro p hp hnp
    have hn : ¬p.Prime := fun h' => hnp (Nat.mem_primesLE.mpr
      ⟨Nat.le_of_lt_succ (mem_range.mp hp),h'⟩)
    rw [Nat.factorization_eq_zero_of_not_prime _ hn,pow_zero]
  apply he.symm.trans_le
  rw [← prod_const]
  apply prod_le_prod
  intro p _
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.pow_factorization_choose_le (by positivity)

theorem prime_supply {j : ℕ} (h : 3 ≤ j) :
    2^j ≤ 2*j*(Nat.primesLE (2^j)).card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h₀ : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
  have he := (lower_binom h₀).trans (upper_binom (by omega))
  rw [← pow_succ',← pow_mul] at he
  have h₁ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  rw [pow_succ' 2 k, mul_assoc]
  simpa only [pow_succ'] using Nat.mul_le_mul_left 2 h₁

theorem factor_bound {m n : ℕ} (hn : n ≤ 2^m) : n.primeFactors.card ≤ m := by
  by_cases hz : n = 0
  · simp [hz]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ n.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod fun _ hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := hn

end CoprimeSums.Upper
