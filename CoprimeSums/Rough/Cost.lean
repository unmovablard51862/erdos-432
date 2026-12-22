module

public import CoprimeSums.Rough.Trial

/-!
# Cost of the trial function

The first band controls the norm from below. Summing the square
estimate for all bands gives the upper bound. An extra cost factor
uses up one copy of geometric decay in the latter calculation.
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums.Rough

namespace Bands.Data

variable {w : ℕ → ℝ} {P : Finset ℕ} {n R m : ℕ} (B : Bands.Data w P n R m)

theorem floor (hm : 0 < m) (hw : ∀ p ∈ P, 0 ≤ w p) :
    volume w P ≤ (6400:ℝ)*R * energy w P B.funOf := by
  refine le_trans (b := 6400*R * ∑ S ∈ B.family 0, weight w S) ?_
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · simpa using B.low 0 hm
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun S => weight w S * B.funOf S ^ 2)
      (B.sub 0 hm) (fun S hs _ => mul_nonneg (weight_nn hw (mem_powerset.mp hs)) (sq_nonneg _)))
    refine sum_le_sum fun S hS => ?_
    have h : 1 ≤ B.funOf S := by
      have h' := single_le_sum (f := decay) (s := (range m).filter fun i => S ∈ B.family i)
        (fun i _ => (decay_pos i).le) (mem_filter.mpr ⟨mem_range.mpr hm,hS⟩)
      simpa only [funOf,show decay 0 = 1 by simp [decay]] using h'
    exact le_mul_of_one_le_right (weight_nn hw (mem_powerset.mp (B.sub 0 hm hS))) (one_le_pow₀ h)

theorem ceiling (hw : ∀ p ∈ P, 0 ≤ w p) :
    (6400:ℝ)*R * energy w P B.funOf ≤ 16 * volume w P := by
  have h := B.square_sum (weight w) (fun _ hs => weight_nn hw (mem_powerset.mp hs))
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (6400:ℝ)*R)).trans
  rw [mul_left_comm,mul_sum]
  have hu (i : ℕ) (hi : i ∈ range m) :
      (6400:ℝ)*R * (decay i ^ 2 * ∑ S ∈ B.family i, weight w S) ≤
        decay i * (2 * volume w P) := by
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (B.high i (mem_range.mp hi)) (sq_nonneg _)).trans
    exact le_of_eq (by unfold decay; field_simp)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hu) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [← sum_mul]
  have hv := volume_one hw
  nlinarith [mul_le_mul_of_nonneg_right (decay_total m) (zero_le_one.trans hv)]

private theorem charge_one (hw : ∀ p ∈ P, 0 ≤ w p) (i : ℕ) (hi : i ∈ range m) :
    (6400:ℝ)*R*R * (decay i^2 * ∑ S ∈ B.family i, weight w S * cost bits S) ≤
      96*n*volume w P := by
  have hc : (R:ℝ) * ∑ S ∈ B.family i, weight w S * cost bits S ≤
      48*n*2^i * ∑ S ∈ B.family i, weight w S := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun S hs => ?_
    have hn := weight_nn hw (mem_powerset.mp (B.sub _ (mem_range.mp hi) hs))
    rw [mul_left_comm,mul_comm (R:ℝ),mul_comm (48 * _ * _)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast B.cap _ (mem_range.mp hi) S hs) hn
  calc
    _ = (decay i^2 * (6400:ℝ)*R) * (R * ∑ S ∈ B.family i, weight w S * cost bits S) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ decay i^2*(6400:ℝ)*R)).trans
      rw [show ∀ x : ℝ, decay i^2 * 6400 * R * (48*n*2^i * x) =
        (decay i^2 * 48*n*2^i) * (6400*R*x) from fun x => by ring]
      apply (mul_le_mul_of_nonneg_left (B.high _ (mem_range.mp hi)) (by positivity)).trans
      exact le_of_eq (by unfold decay; field_simp; ring)

theorem total (hw : ∀ p ∈ P, 0 ≤ w p) :
    (6400:ℝ)*R*R * price w bits P B.funOf ≤ 384*n*m * volume w P := by
  have h := B.square_sum (fun S => weight w S * cost bits S)
    (fun _ hs => mul_nonneg (weight_nn hw (mem_powerset.mp hs)) (Nat.cast_nonneg _))
  have he : price w bits P B.funOf = ∑ S ∈ P.powerset, weight w S * cost bits S * B.funOf S^2 :=
    sum_congr rfl fun _ _ => by ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (6400:ℝ)*R*R)).trans
  rw [mul_left_comm,mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (B.charge_one hw)) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [sum_const,nsmul_eq_mul,card_range]
  exact le_of_eq (by ring)

end Bands.Data
end CoprimeSums.Rough
