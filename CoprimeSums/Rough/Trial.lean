module

public import CoprimeSums.Rough.Bands

/-!
# A trial function for one shift

Combine geometric bands with reciprocal coefficients. For J shifts in
one group, use m bands with 2^m ≤ J. The gain in the first moment is
quadratic in m after squaring, while the cost grows only linearly.
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums.Rough

variable {α : Type*}

noncomputable def linear (w : α → ℝ) (E : Finset α) (F : Finset α → ℝ) :=
  ∑ S ∈ E.powerset, weight w S * F S

noncomputable def energy (w : α → ℝ) (E : Finset α) (F : Finset α → ℝ) :=
  ∑ S ∈ E.powerset, weight w S * F S ^ 2

noncomputable def price (w : α → ℝ) (l : α → ℕ) (E : Finset α) (F : Finset α → ℝ) :=
  ∑ S ∈ E.powerset, weight w S * F S ^ 2 * cost l S

structure Trial (w : α → ℝ) (l : α → ℕ) (E : Finset α) (n J m : ℕ) where
  f : Finset α → ℝ
  nn : ∀ S ∈ E.powerset, 0 ≤ f S
  top : ∀ S ∈ E.powerset, f S ≤ 2
  cap : ∀ S ∈ E.powerset, f S ≠ 0 → cost l S ≤ 48*n
  norm : 1 ≤ energy w E f
  lower : volume w E * energy w E f ≤ 102400 * J * linear w E f ^ 2
  upper : J * linear w E f ^ 2 ≤ volume w E * energy w E f
  avg : (J:ℝ) * m * price w l E f ≤ 384 * n * energy w E f

noncomputable def decay (i : ℕ) := 1 / (2:ℝ)^i

theorem decay_pos (i : ℕ) : 0 < decay i := by unfold decay; positivity

theorem decay_sum {i m : ℕ} (h : i ≤ m) : ∑ j ∈ Ico i m, decay j ≤ 2 * decay i := by
  have ht := sum_Ico_sub (fun j => -(2 * decay j)) h
  have he (j : ℕ) : -(2 * decay (j+1)) - -(2 * decay j) = decay j := by
    unfold decay
    rw [pow_succ]
    field_simp
    ring
  simp_rw [he] at ht
  linarith [decay_pos m]

theorem decay_total (m : ℕ) : ∑ i ∈ range m, decay i ≤ 2 := by
  simpa [Nat.Ico_zero_eq_range,show decay 0 = 1 by simp [decay]] using decay_sum (Nat.zero_le m)

private theorem decay_square {s : Finset ℕ} {m : ℕ} (hs : s ⊆ range m) :
    (∑ i ∈ s, decay i)^2 ≤ 4 * ∑ i ∈ s, decay i ^ 2 := by
  rcases s.eq_empty_or_nonempty with he|h
  · simp [he]
  let a := s.min' h
  have hm : a ∈ s := s.min'_mem _
  have ha := mem_range.mp (hs hm)
  have ht : s ⊆ Ico a m := fun j hj => mem_Ico.mpr ⟨s.min'_le _ hj,mem_range.mp (hs hj)⟩
  have hu := (sum_le_sum_of_subset_of_nonneg ht (fun j _ _ => (decay_pos j).le)).trans
    (decay_sum ha.le)
  apply (pow_le_pow_left₀ (sum_nonneg (fun i _ => (decay_pos i).le)) hu 2).trans
  rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => sq_nonneg (decay i)) hm) (by norm_num)

namespace Bands

/-- The subfamilies are only used at indices i below m. -/
structure Data (w : ℕ → ℝ) (P : Finset ℕ) (n R m : ℕ) where
  family : ℕ → Finset (Finset ℕ)
  sub : ∀ i < m, family i ⊆ P.powerset
  cap : ∀ i < m, ∀ S ∈ family i, cost bits S * R ≤ 48*n*2^i
  low : ∀ i < m, 2^i * volume w P ≤ (6400:ℝ)*R * ∑ S ∈ family i, weight w S
  high : ∀ i < m, (6400:ℝ)*R * ∑ S ∈ family i, weight w S ≤ 2 * 2^i * volume w P

namespace Data

variable {w : ℕ → ℝ} {P : Finset ℕ} {n R m : ℕ} (B : Data w P n R m)

noncomputable def funOf (S : Finset ℕ) :=
  ∑ i ∈ (range m).filter (fun i => S ∈ B.family i), decay i

theorem nn (S : Finset ℕ) : 0 ≤ B.funOf S := sum_nonneg fun _ _ => (decay_pos _).le

theorem top (S : Finset ℕ) : B.funOf S ≤ 2 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => (decay_pos i).le)).trans
    (decay_total m)

theorem support (hR : 2^m ≤ R) {S : Finset ℕ} (h : B.funOf S ≠ 0) :
    cost bits S ≤ 48*n := by
  obtain ⟨i,hi⟩ := nonempty_of_sum_ne_zero h
  obtain ⟨hi,hS⟩ := mem_filter.mp hi
  have h' := B.cap i (mem_range.mp hi) S hS
  apply Nat.le_of_mul_le_mul_right _ (lt_of_lt_of_le (by positivity) hR)
  exact h'.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
    (mem_range.mp hi).le).trans hR))

private theorem interchange (f : Finset ℕ → ℝ) (a : ℕ → ℝ) :
    ∑ S ∈ P.powerset, f S * ∑ i ∈ (range m).filter (fun i => S ∈ B.family i), a i =
      ∑ i ∈ range m, a i * ∑ S ∈ B.family i, f S := by
  simp_rw [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he : P.powerset.filter (· ∈ B.family i) = B.family i :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr (B.sub i (mem_range.mp hi)))
  conv => rhs; rw [← he]
  simp only [sum_filter,mul_ite,mul_zero,mul_comm]

theorem linear_eq : linear w P B.funOf = ∑ i ∈ range m, decay i * ∑ S ∈ B.family i, weight w S :=
  B.interchange (weight w) decay

theorem linear_bounds :
    (m:ℝ) * volume w P ≤ (6400:ℝ)*R * linear w P B.funOf ∧
    (6400:ℝ)*R * linear w P B.funOf ≤ 2*m*volume w P := by
  rw [B.linear_eq,mul_sum]
  have he (i : ℕ) : decay i * 2^i = 1 := by unfold decay; field_simp
  constructor
  · have ht : (m:ℝ) * volume w P = ∑ _i ∈ range m, volume w P := by simp
    rw [ht]
    apply sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (B.low i (mem_range.mp hi)) (decay_pos i).le
    rw [← mul_assoc,he,one_mul,mul_left_comm] at h
    exact h
  · have ht : 2*(m:ℝ)*volume w P = ∑ _i ∈ range m, 2 * volume w P := by
      rw [sum_const,nsmul_eq_mul,card_range]; ring
    rw [ht]
    apply sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (B.high i (mem_range.mp hi)) (decay_pos i).le
    rw [mul_left_comm,← mul_assoc (decay i),mul_left_comm (decay i) 2,he,mul_one] at h
    exact h

theorem square_sum (f : Finset ℕ → ℝ) (hf : ∀ S ∈ P.powerset, 0 ≤ f S) :
    ∑ S ∈ P.powerset, f S * B.funOf S ^ 2 ≤
      4 * ∑ i ∈ range m, decay i ^ 2 * ∑ S ∈ B.family i, f S := by
  rw [← B.interchange f (fun i => decay i ^ 2),mul_sum]
  apply sum_le_sum
  intro S hS
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (decay_square (filter_subset _ _)) (hf S hS)

end Data
end Bands
end CoprimeSums.Rough
