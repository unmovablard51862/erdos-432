module

public import CoprimeSums.Retention

@[expose] public section

open Filter

namespace CoprimeSums

/-- Number of binary digits in 8N, with value 1 at N = 0. -/
def scale (N : ℕ) := Nat.log 2 (8*N) + 1

theorem scale_pos (N : ℕ) : 0 < scale N := Nat.succ_pos _

theorem scale_cut (N : ℕ) : 8*N < 2^scale N :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem scale_ge {j N : ℕ} (h : 2^j ≤ N) : j ≤ scale N :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (h.trans (by have := scale_cut N; omega))

theorem scale_mono : Monotone scale :=
  fun _ _ h => Nat.succ_le_succ (Nat.log_mono_right (Nat.mul_le_mul_left _ h))

theorem scale_tendsto : Tendsto scale atTop atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [eventually_ge_atTop (2^j)] with n hn
  exact scale_ge hn

private theorem sq_le_two_pow {k : ℕ} (h : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2 : ℕ) k]
    nlinarith

/-- Any fixed power of the bit length is eventually at most half of n. -/
theorem scale_pow (d : ℕ) : ∀ᶠ n in atTop, 2 * scale n ^ d ≤ n := by
  filter_upwards [eventually_ge_atTop 1,
    scale_tendsto.eventually (eventually_ge_atTop (2^(2*d+6)))] with n hn h
  let k := Nat.log 2 (8*n)
  let a := Nat.log 2 (scale n)
  have ha : 2*d+6 ≤ a := Nat.le_log_of_pow_le (by decide) h
  have hsq := (sq_le_two_pow (show 4 ≤ a by omega)).trans
    (Nat.pow_log_le_self 2 (scale_pos n).ne')
  change a^2 ≤ k+1 at hsq
  have he : (a+1)*d + 4 ≤ k := by nlinarith
  have hl : scale n ≤ 2^(a+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hbig : scale n ^ d * 16 ≤ 8*n := by
    calc
      _ ≤ (2^(a+1))^d * 2^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _)
      _ = 2^((a+1)*d+4) := by rw [pow_add (2 : ℕ) ((a+1)*d) 4,pow_mul]
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) he
      _ ≤ _ := Nat.pow_log_le_self _ (by omega)
  omega

end CoprimeSums
