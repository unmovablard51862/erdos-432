module

public import CoprimeSums.Upper.Primes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Primorial

/-!
# Finite bounds for logarithmically weighted primes

The coefficient of log x in the lower bound is important. Legendre's
formula and a telescoping majorant for the prime powers suffice.
-/

@[expose] public section

open Finset Real

namespace CoprimeSums.Stability

private theorem step_log {x : ℝ} (hx : 0 < x) :
    x * (log (x+1) - log x) ≤ 1 := by
  rw [← log_div (by positivity) hx.ne']
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hx.le).trans
  field_simp
  linarith

theorem factorial_lower (n : ℕ) :
    n * log n - n ≤ log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : n = 0
    · simp [h]
    have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hq : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) hq.ne']
    linarith [step_log hp]

private noncomputable def correction (n : ℕ) := log n / ((n : ℝ)-1) - log n / n

private theorem correction_full {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Ioc 1 n, correction i ≤ 2 - (2 + log n) / n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one h
    have hi : Ioc 1 (n+1) = insert (n+1) (Ioc 1 n) := by
      ext i
      rw [mem_insert,mem_Ioc,mem_Ioc]
      omega
    rw [hi,sum_insert (by simp)]
    apply (add_le_add_right ih _).trans
    unfold correction
    rw [Nat.cast_succ,add_sub_cancel_right]
    have he : log ((n:ℝ)+1) - log n ≤ 1 := by
      have h' := step_log hp
      by_contra! hh
      nlinarith
    field_simp
    linarith [step_log hp]

private theorem correction_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, correction p ≤ 2 := by
  have hs : Nat.primesLE n ⊆ Ioc 1 n := fun p hp =>
    mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_lt,(Nat.mem_primesLE.mp hp).1⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs ?_) ((correction_full hn).trans ?_)
  · intro i hi _
    have h : (1:ℝ) < i := by exact_mod_cast (mem_Ioc.mp hi).1
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (log_natCast_nonneg i)
      (by linarith) (by linarith))
  · exact sub_le_self _ (div_nonneg (by linarith [log_natCast_nonneg n]) (by positivity))

private theorem factorial_support (n : ℕ) :
    n.factorial.factorization.support ⊆ Nat.primesLE n := by
  intro p hp
  refine Nat.mem_primesLE.mpr ⟨?_,?_⟩
  · exact le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hp)
      (Nat.factorization_factorial_eq_zero_of_lt h)
  · rw [Nat.support_factorization] at hp
    exact Nat.prime_of_mem_primeFactors hp

private theorem factorial_upper (n : ℕ) :
    log (n.factorial : ℝ) ≤ n * ∑ p ∈ Nat.primesLE n, log p / ((p:ℝ)-1) := by
  have hs := factorial_support n
  rw [log_nat_eq_sum_factorization,Finsupp.sum,mul_sum]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (by positivity)
    (log_natCast_nonneg p))).trans
  apply sum_le_sum
  intro p h
  have hp := Nat.prime_of_mem_primesLE h
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h2 : (p-1) * n.factorial.factorization p ≤ n := by
    rw [Nat.sub_one_mul_factorization_factorial hp]
    exact Nat.sub_le _ _
  have h3 : ((p:ℝ)-1) * n.factorial.factorization p ≤ n := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_le]
    exact_mod_cast h2
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : (0:ℝ) < p-1)]
  linarith [mul_le_mul_of_nonneg_right h3 hp.log_pos.le]

theorem weighted_lower {n : ℕ} (hn : 0 < n) :
    log n - 3 ≤ ∑ p ∈ Nat.primesLE n, log p / p := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : log n - 1 ≤ ∑ p ∈ Nat.primesLE n, log p / ((p:ℝ)-1) := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sub,mul_one]
    exact (factorial_lower n).trans (factorial_upper n)
  have hc := correction_sum hn
  unfold correction at hc
  rw [sum_sub_distrib] at hc
  linarith

theorem weighted_upper (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, log p ≤ 2 * n := by
  have h (p) (hp : p ∈ Nat.primesLE n) : (0:ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
  rw [← log_prod (fun p hp => (h p hp).ne')]
  have hl : (∏ p ∈ Nat.primesLE n, (p:ℝ)) ≤ 4^n := by
    rw [← Nat.cast_prod]
    exact_mod_cast primorial_le_four_pow n
  refine (log_le_log (prod_pos h) hl).trans ?_
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow, log_pow]
  push_cast
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem factorial_log (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p:ℝ) * log p =
    log (n.factorial : ℝ) := by
  rw [log_nat_eq_sum_factorization,Finsupp.sum]
  symm
  exact sum_subset (factorial_support n) (fun p _ h => by
    simp [Finsupp.notMem_support_iff.mp h])

theorem weighted_upper_harmonic {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ Nat.primesLE n, log p / p ≤ log n + 2 := by
  have hp' : (0:ℝ) < n := by exact_mod_cast hn
  have he : (n:ℝ) * (∑ p ∈ Nat.primesLE n, log p / p) ≤
      log (n.factorial : ℝ) + ∑ p ∈ Nat.primesLE n, log p := by
    rw [mul_sum,← factorial_log,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have h := Nat.prime_of_mem_primesLE hp
    have h0 : (0:ℝ) < p := by exact_mod_cast h.pos
    have h1 : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial h
        (show Nat.log p n < Nat.log p n + 2 by omega)]
      simpa using single_le_sum (f := fun i => n / p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
    have h2 : (n:ℝ) ≤ p * ((n.factorial.factorization p:ℝ)+1) := by
      exact_mod_cast (Nat.lt_mul_div_succ n h.pos).le.trans
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ h1))
    rw [← mul_div_assoc,div_le_iff₀ h0]
    linarith [mul_le_mul_of_nonneg_right h2 h.log_pos.le]
  have hf : log (n.factorial:ℝ) ≤ n * log n := by
    rw [← log_pow,← Nat.cast_pow]
    exact log_le_log (by exact_mod_cast Nat.factorial_pos n)
      (by exact_mod_cast Nat.factorial_le_pow n)
  apply le_of_mul_le_mul_left _ hp'
  linarith [weighted_upper n]

end CoprimeSums.Stability
