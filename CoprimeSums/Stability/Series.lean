module

public import CoprimeSums.Stability.Primes

/-!
# Passing from a logarithmically weighted square bound to absolute summability

Cut at 2^(4^n). On each new interval use the inequality t ≤ t²+1
at t = 2^n d(p). The prime weight of a shell is bounded using
the elementary factorial estimate. An explicit tail telescopes.
-/

@[expose] public section

open Finset Filter Real

namespace CoprimeSums.Stability

def cut (n : ℕ) := 2^(4^n)

theorem cut_mono : Monotone cut := fun _ _ h =>
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem cut_ge (n : ℕ) : n ≤ cut n :=
  Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (show 2 ≤ 4 by decide) n).trans
    Nat.lt_two_pow_self.le)

theorem log_cut (n : ℕ) :
    (4:ℝ)^n ≤ 2 * log (cut n) ∧ log (cut n) ≤ (4:ℝ)^n := by
  unfold cut
  push_cast
  rw [log_pow]
  push_cast
  have h₁ := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h₁ h₂
  constructor <;> nlinarith [show (0:ℝ) < 4^n by positivity]

private theorem pointwise (n p : ℕ) (hp : cut n < p) (u : ℝ) :
    (2:ℝ)^n * (u/p) ≤
      2 * (log p / p * u^2) + 2 / 4^n * (log p / p) := by
  have hc : (0:ℝ) < cut n := by unfold cut; positivity
  have hl := log_le_log hc (by exact_mod_cast hp.le : (cut n:ℝ) ≤ p)
  have hm : (4:ℝ)^n ≤ 2 * log p := by linarith [(log_cut n).1]
  have ht : (2:ℝ)^n * u ≤ 4^n*u^2 + 1 := by
    have ht' : ((2:ℝ)^n * u)^2 = 4^n*u^2 := by
      rw [mul_pow,← pow_mul,mul_comm n, pow_mul]
      norm_num
    nlinarith [sq_nonneg ((2:ℝ)^n*u - 1/2)]
  have hp' : 0 < (p:ℝ) := hc.trans_le (by exact_mod_cast hp.le)
  have hw : (2:ℝ)^n * u ≤ 2 * log p * u^2 + 2 * log p / 4^n := by
    apply ht.trans
    exact add_le_add (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
      ((one_le_div (by positivity : (0:ℝ) < 4^n)).mpr hm)
  apply le_trans _ (le_trans (div_le_div_of_nonneg_right hw hp'.le) _)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

variable {d : ℕ → ℝ} {C : ℝ}

private theorem shell (n : ℕ)
    (hs : ∑ p ∈ Nat.primesLE (cut (n+1)), log p / p * (d p)^2 ≤ C * ((n+1:ℕ) + (1:ℝ))) :
    (2:ℝ)^n * ∑ p ∈ Nat.primesLE (cut (n+1)) \ Nat.primesLE (cut n), d p / p ≤
      (2*C + 12) * (n+2) := by
  let P := Nat.primesLE (cut (n+1)) \ Nat.primesLE (cut n)
  have hp (p : ℕ) (h : p ∈ P) : cut n < p := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    exact lt_of_not_ge fun hl => h₂ (Nat.mem_primesLE.mpr ⟨hl,Nat.prime_of_mem_primesLE h₁⟩)
  have hv : ∑ p ∈ P, log p / p ≤ 6 * (4:ℝ)^n := by
    apply (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => div_nonneg (log_natCast_nonneg p) (by positivity))).trans
    have ht := (weighted_upper_harmonic
      (show 0 < cut (n+1) by unfold cut; positivity)).trans (add_le_add_left (log_cut (n+1)).2 _)
    rw [pow_succ] at ht
    exact ht.trans (by linarith [one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n := n)])
  have hu : ∑ p ∈ P, log p / p * (d p)^2 ≤ C * (n + (2:ℝ)) := by
    apply (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => mul_nonneg (div_nonneg (log_natCast_nonneg p) (by positivity))
        (sq_nonneg _))).trans
    push_cast at hs
    exact hs.trans_eq (by ring)
  have ht : (2:ℝ) / 4^n * (∑ p ∈ P, log p / p) ≤ 12 := by
    exact (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2/4^n)).trans
      (by field_simp; norm_num)
  rw [mul_sum]
  refine (sum_le_sum fun p h => pointwise n p (hp p h) (d p)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  change 2 * (∑ p ∈ P, log p / p * (d p)^2) + 2 / 4^n * (∑ p ∈ P, log p / p) ≤ _
  linarith

private noncomputable def tail (C : ℝ) (n : ℕ) := (2*C + 12) * (2*n + 6) / (2:ℝ)^n

private theorem tail_step {n : ℕ}
    (hs : ∑ p ∈ Nat.primesLE (cut (n+1)), log p / p * (d p)^2 ≤ C * ((n+1:ℕ) + (1:ℝ))) :
    (∑ p ∈ Nat.primesLE (cut (n+1)), d p / p) + tail C (n+1) ≤
      (∑ p ∈ Nat.primesLE (cut n), d p / p) + tail C n := by
  have ht := shell n hs
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono (cut_mono (Nat.le_succ n)))] at ht
  unfold tail
  rw [Nat.cast_succ,pow_succ]
  field_simp
  linarith

/-- Absolute convergence with harmonic prime weight. -/
theorem summable_of_weighted (hd : ∀ p, 0 ≤ d p) (hc : 0 ≤ C)
    (hs : ∀ᶠ n in atTop, ∑ p ∈ Nat.primesLE (cut n), log p / p * (d p)^2 ≤ C * (n+1)) :
    Summable (fun p : ℕ => if Nat.Prime p then d p / p else 0) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hs
  let L := (∑ p ∈ Nat.primesLE (cut m), d p / p) + tail C m
  have hu (n : ℕ) (hn : m ≤ n) : (∑ p ∈ Nat.primesLE (cut n), d p / p) + tail C n ≤ L := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (tail_step (hm (n+1) (by omega))).trans ih
  refine summable_of_sum_range_le (c := L) (fun p => ?_) (fun t => ?_)
  · split
    · exact div_nonneg (hd _) (by positivity)
    · exact le_rfl
  · let n := max t m
    rw [← sum_filter]
    have ht : 0 ≤ tail C n := by unfold tail; positivity
    have hp : (range t).filter Nat.Prime ⊆ Nat.primesLE (cut n) := by
      intro p h
      obtain ⟨hr,hq⟩ := mem_filter.mp h
      exact Nat.mem_primesLE.mpr ⟨(mem_range.mp hr).le.trans
        ((le_max_left t m).trans (cut_ge n)),hq⟩
    exact (sum_le_sum_of_subset_of_nonneg hp (fun p _ _ => div_nonneg (hd _) (by positivity))).trans
      ((le_add_of_nonneg_right ht).trans (hu n (le_max_right ..)))

end CoprimeSums.Stability
