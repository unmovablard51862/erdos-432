module

public import CoprimeSums.Brun.Partition

/-!
# Distribution of the prime restrictions

Each interval (2^k, 2^(k+1)] has at most 4·2^k/k primes by the primorial
bound. Grouping these intervals from k = t to 4t-1 gives total local
density at most 12r. For the very largest primes only their number matters.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Brun

variable {R : ℕ → Finset ℕ} {P : Finset ℕ} {n r k : ℕ}

theorem card_of_bound (hv : Valid R P r) (hb : ∀ p ∈ P, p ≤ n) : P.card ≤ n := by
  have hs : P ⊆ Ioc 0 n := fun p hp => mem_Ioc.mpr ⟨(hv.prime _ hp).pos,hb p hp⟩
  simpa using card_le_card hs

private theorem load_of_lower (hv : Valid R P r) (hn : 0 < n)
    (hp : ∀ p ∈ P, n ≤ p) :
    load R P ≤ P.card * ((r : ℝ) / n) := by
  have h (p : ℕ) (h : p ∈ P) : rate R p ≤ (r : ℝ) / n := by
    unfold rate
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hv.bound p h)) (Nat.cast_nonneg p)).trans
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (hp p h))
  simpa only [load,nsmul_eq_mul] using sum_le_card_nsmul P (rate R) ((r : ℝ) / n) h

theorem load_tail (hv : Valid R P r) (hn : 0 < n) (hc : P.card ≤ n)
    (hp : ∀ p ∈ P, n ≤ p) : load R P ≤ 12 * r := by
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (load_of_lower hv hn hp).trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity : 0 ≤ (r : ℝ)/n)).trans
  rw [mul_div_cancel₀ _ h.ne']
  linarith [Nat.cast_nonneg (α := ℝ) r]

private theorem dyadic_load (hv : Valid R P r) (hn : 0 < n) (hk : n ≤ k)
    (h : ∀ p ∈ P, 2^k < p ∧ p ≤ 2^(k+1)) :
    load R P ≤ 4 * (r : ℝ) / n := by
  have hs : P ⊆ window (max 0 (2^k)) (2^(k+1)) := by
    intro p hp
    exact mem_window.mpr ⟨(h _ hp).2,hv.prime _ hp,by simpa using (h _ hp).1⟩
  have hc := (Nat.mul_le_mul hk (card_le_card hs)).trans (dyadic_card k 0)
  have he : (n : ℝ) * P.card ≤ 4 * (2 : ℝ)^k := by exact_mod_cast hc
  have hlow := load_of_lower hv (show 0 < (2:ℕ)^k by positivity)
    (fun p hp => (h p hp).1.le)
  apply hlow.trans
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

theorem load_shell (hv : Valid R P r) (hn : 0 < n)
    (hp : ∀ p ∈ P, 2^n < p ∧ p ≤ 2^(4*n)) : load R P ≤ 12*r := by
  let bin := fun p => Nat.log 2 (p-1)
  have hb (p : ℕ) (h : p ∈ P) : bin p ∈ Ico n (4*n) := by
    obtain ⟨h1,h2⟩ := hp p h
    have := (hv.prime p h).one_lt
    exact mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) (by omega),
      Nat.log_lt_of_lt_pow (by omega) (by omega)⟩
  have bound (k : ℕ) (hk : k ∈ Ico n (4*n)) :
      (∑ p ∈ P with bin p = k, rate R p) ≤ 4 * (r : ℝ) / n := by
    apply dyadic_load (hv.subset (filter_subset _ _)) hn (mem_Ico.mp hk).1
    intro p h
    obtain ⟨h1,e⟩ := mem_filter.mp h
    have := (hv.prime p h1).one_lt
    have h2 : 2^(bin p) ≤ p-1 := Nat.pow_log_le_self _ (by omega)
    have h3 : p-1 < 2^(bin p+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    rw [e] at h2 h3
    omega
  unfold load
  rw [← sum_fiberwise_of_maps_to hb]
  apply (sum_le_card_nsmul _ _ _ bound).trans
  rw [Nat.card_Ico,show 4*n-n = 3*n by omega,nsmul_eq_mul]
  push_cast
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact le_of_eq (by field_simp; ring)

end CoprimeSums.Brun
