module

public import CoprimeSums.Stability.Classes

/-!
# Stability through the square root of the cutoff

For primes beyond the smaller sample size the normalized error can
be large for purely discrete reasons. Truncate it at one, and use
an upper bound on the weight of this final range of primes.
-/

@[expose] public section

open Filter Finset Real
open scoped Pointwise

namespace CoprimeSums.Stability

variable {A B : Set ℕ} {x z a b k : ℕ}

theorem truncate_budget (h : (A+B).Pairwise Nat.Coprime)
    (ha : z ≤ side A x) (hb : z ≤ side B x) (hz : 0 < z) (hz' : z ≤ x.sqrt) :
    ∑ p ∈ Nat.primesLE x.sqrt, log p / p * min 1 (splitError A B x p) ≤
      3 * log x - log (side A x) - log (side B x) - 4 * log z + 29 := by
  have hq := hz.trans_le hz'
  have hl : 2 * log x.sqrt ≤ log x := by
    have t : log ((x.sqrt:ℝ)^2) ≤ log x := log_le_log (by positivity)
      (by exact_mod_cast Nat.sqrt_le' x)
    simpa [log_pow] using t
  have hl' : log x.sqrt ≤ log z + (log x - 2 * log z) := by
    have ht : log z ≤ log x.sqrt := log_le_log (by positivity) (by exact_mod_cast hz')
    linarith
  have hs := Nat.primesLE_mono hz'
  rw [← sum_sdiff hs]
  have tail : ∑ p ∈ Nat.primesLE x.sqrt \ Nat.primesLE z,
      log p / p * min 1 (splitError A B x p) ≤ log x - 2 * log z + 5 := by
    calc
      _ ≤ ∑ p ∈ Nat.primesLE x.sqrt \ Nat.primesLE z, log p / p := by
        apply sum_le_sum
        intro p _
        exact mul_le_of_le_one_right (div_nonneg (log_natCast_nonneg p) (by positivity))
          (min_le_left ..)
      _ ≤ _ := by
        rw [sum_sdiff_eq_sub hs]
        linarith [weighted_upper_harmonic hq,weighted_lower hz]
  have head : ∑ p ∈ Nat.primesLE z, log p / p * min 1 (splitError A B x p) ≤
      2 * log x - log (side A x) - log (side B x) - 2 * log z + 24 := by
    apply le_trans _ (split_budget h ha hb hz)
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (min_le_right ..)
      (div_nonneg (log_natCast_nonneg p) (by positivity))
  linarith

private theorem scale_log (h : x ≤ a * b * scale x ^ k) (hx : 0 < x) :
    log x ≤ log a + log b + k * log (scale x) := by
  have ha := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (hx.trans_le h))
  have hb := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (hx.trans_le h))
  have hm := scale_pos x
  have hl := log_le_log (by positivity : 0 < (x:ℝ))
    (show (x:ℝ) ≤ ((a * b * scale x^k : ℕ):ℝ) by exact_mod_cast h)
  push_cast at hl
  rwa [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow] at hl

private theorem sqrt_lower (hx : 0 < x) (k : ℕ) :
    x ≤ x.sqrt ^ 2 * scale x^(2*k+29) := by
  have hs : 4 ≤ scale x := (show 4 ≤ scale 1 by decide).trans (scale_mono hx)
  have ht : x.sqrt.succ ≤ 2 * x.sqrt := by have := Nat.sqrt_pos.mpr hx; omega
  calc
    _ ≤ (2 * x.sqrt)^2 := (Nat.lt_succ_sqrt' x).le.trans (Nat.pow_le_pow_left ht _)
    _ = x.sqrt^2 * 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hs.trans (Nat.le_self_pow (by omega) _))

theorem peaks (ha : A.Infinite) (hb : B.Infinite) (h : (A+B).Pairwise Nat.Coprime) (k : ℕ) :
    ∀ᶠ x in atTop, x ≤ sumsetCounting A B x * scale x^k →
      ∑ p ∈ Nat.primesLE x.sqrt, log p / p * min 1 (splitError A B x p) ≤
        (5 * k + 58) * log (scale x) + 29 := by
  filter_upwards [balance_at_peaks ha hb h k,eventually_ge_atTop 1] with x hl hx
  intro ht
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := hl ht
  let z := min (min (side A x) (side B x)) x.sqrt
  have hz : x ≤ z^2 * scale x^(2*k+29) := by
    have hs := sqrt_lower hx k
    unfold z
    rcases min_choice (min (side A x) (side B x)) x.sqrt with h' | h' <;> rw [h']
    · rcases min_choice (side A x) (side B x) with e | e
      · rw [e]; exact h₁
      · rw [e]; exact h₂
    · exact hs
  have hz' : 0 < z := Nat.pos_of_ne_zero fun he => by
    rw [he,zero_pow (by decide : 2 ≠ 0),zero_mul] at hz
    exact Nat.not_le.mpr hx hz
  have hu := scale_log (ht.trans (Nat.mul_le_mul_right _ (sumset_le_product A B x))) hx
  rw [sq] at hz
  have hv := scale_log hz hx
  push_cast at hv
  refine (truncate_budget h (z := z) ?_ ?_ hz' (min_le_right ..)).trans ?_
  · exact (min_le_left ..).trans (min_le_left ..)
  · exact (min_le_left ..).trans (min_le_right ..)
  · linarith

end CoprimeSums.Stability
