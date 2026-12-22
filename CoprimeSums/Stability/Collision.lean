module

public import CoprimeSums.Stability.Primes
public import CoprimeSums.Upper.Sums

/-!
# The logarithmic budget for collisions

The residue labels may be permuted independently at each prime.
This allows us to compare A and B after reflecting one of them.
-/

@[expose] public section

open Finset Real

namespace CoprimeSums.Stability

theorem sum_div (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv,sum_mul]

variable {A P I : Finset ℕ} {x p a b : ℕ} {f : ℕ → ℕ}

/-- The empirical distribution of f on A. -/
noncomputable def freq (A : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((A.filter (fun a => f a = i)).card : ℝ) / A.card

theorem freq_nn (A : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) : 0 ≤ freq A f i := by
  unfold freq
  positivity

theorem freq_sum (ha : 0 < A.card) (hf : ∀ a ∈ A, f a ∈ I) :
    ∑ i ∈ I, freq A f i = 1 := by
  unfold freq
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise hf]
  exact div_self (by positivity)

theorem freq_zero {i : ℕ} (hi : i ∉ A.image f) : freq A f i = 0 := by
  have he : A.filter (fun a => f a = i) = ∅ := filter_eq_empty_iff.mpr
    (fun a ha he => hi (mem_image.mpr ⟨a,ha,he⟩))
  simp [freq,he]

/-- Collision probability of two independent uniform samples. -/
noncomputable def collision (A : Finset ℕ) (p : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range p, (freq A f i)^2

private theorem count_collisions (hf : ∀ a ∈ A, f a ∈ range p) :
    collision A p f =
      (∑ a ∈ A, ∑ b ∈ A, if f b = f a then (1:ℝ) else 0) / (A.card:ℝ)^2 := by
  let w := fun y => ((A.filter (fun a => f a = y)).card : ℝ)
  have he : ∑ y ∈ range p, (w y)^2 = ∑ a ∈ A, ∑ b ∈ A,
      if f b = f a then (1:ℝ) else 0 := by
    calc
      _ = ∑ y ∈ range p, ∑ a ∈ A with f a = y, w (f a) := by
        apply sum_congr rfl
        intro y _
        have h : (∑ a ∈ A with f a = y, w (f a)) =
            ∑ _a ∈ A with f _a = y, w y := sum_congr rfl fun a ha =>
          congrArg w (mem_filter.mp ha).2
        rw [h,sum_const,nsmul_eq_mul,sq]
      _ = ∑ a ∈ A, w (f a) := sum_fiberwise_of_maps_to hf _
      _ = _ := by simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,w]
  simp only [collision, freq, div_pow, ← sum_div, ← he, w]

private theorem factor_sum {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, log p ≤ log n := by
  have h (p) (hp : p ∈ n.primeFactors) : (0:ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← log_prod (fun p hp => (h p hp).ne')]
  apply log_le_log (prod_pos h)
  rw [← Nat.cast_prod]
  exact_mod_cast (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _))

private theorem diff_log (hp : ∀ p ∈ P, Nat.Prime p) (ha : a ≤ x) (h : b < a) :
    ∑ p ∈ P with b ≡ a [MOD p], log p ≤ log x := by
  have hs : P.filter (fun p => b ≡ a [MOD p]) ⊆ (a-b).primeFactors := by
    intro p hp'
    obtain ⟨hmem,he⟩ := mem_filter.mp hp'
    exact Nat.mem_primeFactors.mpr ⟨hp _ hmem,(Nat.modEq_iff_dvd' h.le).mp he,
      (Nat.sub_pos_of_lt h).ne'⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => log_natCast_nonneg p)).trans
  apply (factor_sum (Nat.sub_pos_of_lt h)).trans
  exact log_le_log (by exact_mod_cast Nat.sub_pos_of_lt h)
    (by exact_mod_cast (Nat.sub_le a b).trans ha)

private theorem pair_log (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : a ≤ x) (hb : b ≤ x) {g : ℕ → ℕ → ℕ}
    (hg : ∀ p ∈ P, g p b = g p a → b ≡ a [MOD p]) :
    (∑ p ∈ P, log p * (if g p b = g p a then (1:ℝ) else 0)) ≤
      log x + if a=b then ∑ p ∈ P, log p else 0 := by
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  by_cases he : a=b
  · subst b
    simp [log_natCast_nonneg]
  rw [ite_eq_right he,add_zero]
  have hs : P.filter (fun p => g p b = g p a) ⊆ P.filter (fun p => b ≡ a [MOD p]) := by
    intro p h
    obtain ⟨h',he'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h',hg p h' he'⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => log_natCast_nonneg p)).trans
  rcases lt_or_gt_of_ne he with h|h
  · have h' : P.filter (fun p => b ≡ a [MOD p]) = P.filter (fun p => a ≡ b [MOD p]) :=
      filter_congr fun _ _ => ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
    rw [h']
    exact diff_log hp hb h
  · exact diff_log hp ha h

theorem collision_budget (ha : 0 < A.card) (hx : ∀ a ∈ A, a ≤ x)
    (hp : ∀ p ∈ P, Nat.Prime p) {g : ℕ → ℕ → ℕ}
    (hgr : ∀ p ∈ P, ∀ a ∈ A, g p a ∈ range p)
    (hg : ∀ p ∈ P, ∀ a b, g p b = g p a → b ≡ a [MOD p]) :
    ∑ p ∈ P, log p * collision A p (g p) ≤
      log x + (∑ p ∈ P, log p) / A.card := by
  have ha' : 0 < (A.card:ℝ) := by exact_mod_cast ha
  calc
    _ = (∑ p ∈ P, ∑ a ∈ A, ∑ b ∈ A, log p *
        (if g p b = g p a then (1:ℝ) else 0)) / (A.card:ℝ)^2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro p h
      rw [count_collisions (hgr p h),← mul_div_assoc]
      simp only [mul_sum]
    _ ≤ (∑ a ∈ A, ∑ b ∈ A,
        (log x + if a=b then ∑ p ∈ P, log p else 0)) / (A.card:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [sum_comm]
      apply sum_le_sum
      intro a ha
      rw [sum_comm]
      exact sum_le_sum fun b hb => pair_log hp (hx _ ha) (hx _ hb) (fun p h => hg p h a b)
    _ = _ := by
      have he (a : ℕ) (h : a ∈ A) : (∑ b ∈ A, (log x +
          if a=b then ∑ p ∈ P, log p else 0)) = A.card * log x + ∑ p ∈ P, log p := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq_of_mem _ _ _ h]
      rw [sum_congr rfl he, sum_const,nsmul_eq_mul]
      field_simp

end CoprimeSums.Stability
