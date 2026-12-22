module

public import CoprimeSums.Stability.Defect
public import CoprimeSums.Stability.Series

/-!
# A necessary condition for recurring near-linear growth

Write L(x) for the number of binary digits of 8x. If for every large
y some cutoff x ≥ y with L(x) ≤ L(y)^r has at least x/L(x)^k distinct
sums, then the permanent residue defects have a convergent harmonic
prime sum. Equivalently, divergence forces arbitrarily late intervals
without such a cutoff, for every fixed k and r.

No hypothesis about uniqueness of representations is used.
-/

@[expose] public section

open Finset Filter Real
open scoped Pointwise

namespace CoprimeSums

/-- The two intervals may have different locations and lengths. -/
theorem rectangle_bound {A B : Set ℕ} (h : (A+B).Pairwise Nat.Coprime)
    (u v x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    let a := (part A u x).card
    let b := (part B v y).card
    (a:ℝ) * b * (min a b : ℕ)^2 ≤ exp 24 * x * y := by
  have hs (a) (ha : a ∈ part A u x) (b) (hb : b ∈ part B v y) :
      u+v+a+b ∈ A+B := by
    rw [show u+v+a+b = (u+a)+(v+b) by omega]
    exact Set.add_mem_add (mem_part.mp ha).2 (mem_part.mp hb).2
  exact Stability.Free_product (s := u+v) (A := part A u x) (B := part B v y)
    (fun a ha b hb c hc d hd => h (hs a ha b hb) (hs c hc d hd)) hx hy
    (fun _ ha => (mem_part.mp ha).1) (fun _ hb => (mem_part.mp hb).1)

namespace Stability

variable {A B : Set ℕ} {x y a d : ℕ}

private theorem fourth (hx : 0 < x) (hs : scale x^(2*d) ≤ x)
    (ha : x ≤ a^2 * scale x^d) : x ≤ a^4 := by
  apply Nat.le_of_mul_le_mul_right _ hx
  calc
    x*x ≤ (a^2 * scale x^d)^2 := by rw [← sq]; exact Nat.pow_le_pow_left ha _
    _ = a^4 * scale x^(2*d) := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm d]
    _ ≤ _ := Nat.mul_le_mul_left _ hs

theorem permanent (ha : A.Infinite) (hb : B.Infinite)
    (h : (A+B).Pairwise Nat.Coprime) (k : ℕ) :
    ∀ᶠ x in atTop, x ≤ sumsetCounting A B x * scale x^k → ∀ z : ℕ, z^4 ≤ x →
      ∑ p ∈ Nat.primesLE z, log p / p * (defect A B p)^2 ≤
        4 * ((5 * k + 58) * log (scale x) + 29) := by
  filter_upwards [peaks ha hb h k,balance_at_peaks ha hb h k,scale_pow (2*(2*k+29)),
    eventually_ge_atTop 1] with x ht hl hs hx
  intro hn z hz
  have hz' : z ≤ side A x := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    (hz.trans (fourth hx ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hs) (hl hn).1.2))
  have hq : z ≤ x.sqrt := by
    rw [Nat.le_sqrt']
    by_cases h0 : z = 0
    · simp [h0]
    · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (show 2 ≤ 4 by decide)).trans hz
  apply le_trans _ (mul_le_mul_of_nonneg_left (ht hn) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hq) ?_)
  · apply sum_le_sum
    intro p hp
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
    rw [mul_left_comm 4]
    exact mul_le_mul_of_nonneg_left (defect_bound h hp' (hle.trans hz'))
      (div_nonneg hp'.log_pos.le (by positivity))
  · exact fun p _ _ => mul_nonneg (by norm_num)
      (mul_nonneg (div_nonneg (log_natCast_nonneg _) (by positivity))
        (le_min zero_le_one (error_nn ..)))

private theorem cut_scale (n : ℕ) : log (scale ((cut n)^4)) ≤ 4 * (n+1) := by
  have he : scale ((cut n)^4) = 4^n*4+4 := by
    unfold scale cut
    rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_add,Nat.log_pow (by decide)]
    omega
  have hu : scale ((cut n)^4) ≤ 2^(2*n+3) := by
    rw [he,pow_add,pow_mul]
    have hp : 0 < (4:ℕ)^n := by positivity
    norm_num
    omega
  have hp : 0 < (scale ((cut n)^4) : ℝ) := by exact_mod_cast scale_pos _
  have h' := log_le_log hp (by exact_mod_cast hu : (scale ((cut n)^4):ℝ) ≤ 2^(2*n+3))
  rw [log_pow] at h'
  push_cast at h'
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem cut_late : Tendsto (fun n => (cut n)^4) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  exact fun n => (cut_ge n).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)

theorem weighted_defect (ha : A.Infinite) (hb : B.Infinite)
    (h : (A+B).Pairwise Nat.Coprime) (k r : ℕ)
    (hr : ∀ᶠ y in atTop, ∃ x ≥ y, scale x ≤ scale y^r ∧ x ≤ sumsetCounting A B x * scale x^k) :
    ∀ᶠ n in atTop, ∑ p ∈ Nat.primesLE (cut n), log p / p * (defect A B p)^2 ≤
      (16 * (5*k + 58) * r + 116) * (n+1) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (permanent ha hb h k)
  filter_upwards [cut_late.eventually (eventually_ge_atTop m),cut_late.eventually hr]
    with n hmn hn
  obtain ⟨x,hx,hs,ht⟩ := hn
  have hl : log (scale x) ≤ r * log (scale ((cut n)^4)) := by
    rw [← log_pow,← Nat.cast_pow]
    exact log_le_log (by exact_mod_cast scale_pos _) (by exact_mod_cast hs)
  apply (hm x (hmn.trans hx) ht (cut n) hx).trans
  have hu := hl.trans (mul_le_mul_of_nonneg_left (cut_scale n) (by positivity))
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 5*k + 58)]

end Stability

variable {A B : Set ℕ}

/-- A static condition for near-linear peaks recurring in every sufficiently
late window. The contribution at p uses all of A and B. -/
theorem summable_defect (ha : A.Infinite) (hb : B.Infinite)
    (h : (A+B).Pairwise Nat.Coprime) (k r : ℕ)
    (hr : ∀ᶠ y in atTop, ∃ x ≥ y, scale x ≤ scale y^r ∧ x ≤ sumsetCounting A B x * scale x^k) :
    Summable (fun p : ℕ => if Nat.Prime p then defect A B p / p else 0) :=
  Stability.summable_of_weighted (defect_nn A B) (by positivity)
    (Stability.weighted_defect ha hb h k r hr)

/-- In particular the series converges if the lower bound holds everywhere eventually. -/
theorem summable_defect_uniform (ha : A.Infinite) (hb : B.Infinite)
    (h : (A+B).Pairwise Nat.Coprime) (k : ℕ)
    (hr : ∀ᶠ x in atTop, x ≤ sumsetCounting A B x * scale x^k) :
    Summable (fun p : ℕ => if Nat.Prime p then defect A B p / p else 0) := by
  apply summable_defect ha hb h k 1
  filter_upwards [hr] with y hy
  exact ⟨y,le_rfl,by simp,hy⟩

/-- Divergence obstructs recurring near-linear peaks even in very long windows. -/
theorem gaps_of_defect (ha : A.Infinite) (hb : B.Infinite)
    (h : (A+B).Pairwise Nat.Coprime)
    (hd : ¬Summable (fun p : ℕ => if Nat.Prime p then defect A B p / p else 0))
    (k r m : ℕ) :
    ∃ y ≥ m, ∀ x ≥ y, scale x ≤ scale y^r → sumsetCounting A B x * scale x^k < x := by
  by_contra! he
  apply hd
  apply summable_defect ha hb h k r
  filter_upwards [eventually_ge_atTop m] with y hy
  exact he y hy

end CoprimeSums
