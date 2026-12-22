module

public import CoprimeSums.Rough.Hit
public import CoprimeSums.Rough.Groups

/-!
# Fixing an absolute exponent

The interval length is 2^(100000 n), the threshold for small primes
is 2^n. The constants leave ample room for the progression modulus,
the two test terms and the pointwise estimate for a translation.
-/

@[expose] public section

open Finset CoprimeSums.Brun

namespace CoprimeSums.Rough

def length (n : ℕ) : ℕ := 2^(100000*n)
def degree (n : ℕ) : ℕ := 8192*n
noncomputable def error (n : ℕ) : ℝ := 2^(9 * degree n+2)

variable {U P : Finset ℕ} {n M : ℕ}

theorem length_pos (n : ℕ) : 0 < length n := by unfold length; positivity

theorem fits (h : Setup U P n) (hm : 0 < M) (hm' : M ≤ 2^n) :
    Fits U P ((length n:ℝ)/M) (error n) := by
  have hn := h.pos
  have hN := length_pos n
  have h₁ : (U.card:ℝ)+1 ≤ 2^n := by
    have hs := (Nat.succ_le_succ h.shifts).trans (Nat.lt_two_pow_self (n := n))
    exact_mod_cast hs
  have h₂ : (P.card:ℝ) ≤ 2^n := by exact_mod_cast h.primes
  have h₃ : (U.card:ℝ)*P.card + 1 ≤ 2^(n+n+1) := by
    have hpow : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    rw [pow_succ,pow_add]
    nlinarith [mul_le_mul (by linarith : (U.card:ℝ) ≤ 2^n) h₂ (Nat.cast_nonneg _) (by positivity)]
  have h₄ : 102400*(U.card+1:ℝ) ≤ 2^(17+n) := by
    rw [pow_add]
    exact mul_le_mul (by norm_num) h₁ (by positivity) (by positivity)
  refine ⟨by positivity,by unfold error; positivity,?_⟩
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2^4 * 2^(n+n+1) * error n * (2^(17+n))^2 * (2:ℝ)^n := by
      have he : 0 ≤ error n := by unfold error; positivity
      apply mul_le_mul _ (by exact_mod_cast hm') (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) h₄ _) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h₃ (by positivity) (by positivity)) he
    _ ≤ _ := by
      unfold length error degree
      push_cast
      rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem spread (hn : 0 < n) (hm : 0 < M) (hm' : M ≤ 2^n) :
    (2:ℝ)^(20000*n) * (2^(3*degree n+1))^2 * 4 ≤ (length n:ℝ) / M := by
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (by exact_mod_cast hm' : (M:ℝ) ≤ 2^n) (by positivity)).trans
  unfold length degree
  push_cast
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def interval (n M r : ℕ) := slice (length n + 1) (length n) M r

theorem mem_interval {r b : ℕ} :
    b ∈ interval n M r ↔ (length n < b ∧ b ≤ 2*length n) ∧ b ≡ r [MOD M] := by
  rw [interval,slice,mem_filter,mem_Ico]
  apply and_congr_left'
  omega

def threshold (b : ℕ) := 2^(Nat.log 2 b / 100000)

theorem threshold_eq {b : ℕ} (hb : length n < b ∧ b ≤ 2*length n) :
    threshold b = 2^n := by
  have hl : 100000*n ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by decide) hb.1.le
  have hu : Nat.log 2 b ≤ 100000*n+1 := by
    have h' := Nat.log_mono_right (b := 2) hb.2
    rw [length,mul_comm,← pow_succ,Nat.log_pow (by decide)] at h'
    exact h'
  unfold threshold
  rw [show Nat.log 2 b / 100000 = n by omega]

def roughAt (a : ℕ) : Set ℕ := {b | ∀ p, Nat.Prime p → p ≤ threshold b → ¬p ∣ a+b}

def roughHits (H : Finset ℕ) : Set ℕ := ⋃ a ∈ H, roughAt a

def roughJoint (S : Finset ℕ) : Set ℕ := {b | ∀ a ∈ S, b ∈ roughAt a}

theorem clear_rough {W a b : ℕ} {Y : Finset Cell}
    (h : Setup U (window W (2^n)) n) (ha : a ∈ U) (hb : b ∈ candidates W (length n) U)
    (hy : flags U (window W (2^n)) b Y ≠ 0) (hc : Y ∈ clearAt (window W (2^n)) a) :
    b ∈ roughAt a := by
  obtain ⟨hi,hs⟩ := mem_candidates.mp hb
  intro p hp ht
  rw [threshold_eq hi] at ht
  rcases le_or_gt p W with h'|h'
  · exact hs a ha p (Nat.mem_primesLE.mpr ⟨h',hp⟩)
  · have hx := mem_window.mpr ⟨ht,hp,h'⟩
    exact flags_avoid h.toValid ha hy hx
      (disjoint_left.mp hc (mem_product.mpr ⟨mem_singleton_self _,hx⟩))

end CoprimeSums.Rough
