module

public import CoprimeSums.Rough.Mertens

/-!
# A reservoir of cheap subsets of primes

The bias allows a later coupling with independent events. It changes
each factor by a quantity bounded by a constant times 1/p².
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums.Rough

noncomputable def bias (k p : ℕ) := 1 / ((p:ℝ) - (2*k+1))

variable {n d W k p : ℕ} {P Q : Finset ℕ}

theorem bias_bounds (h : 8*(2*k+1) < p) :
    0 ≤ bias k p ∧ bias k p ≤ 1 ∧ reci p ≤ bias k p ∧ bias k p ≤ 2 * reci p ∧
    1 + bias k p ≤ (1 + reci p) * (1 + 2*(2*(k:ℝ)+1) * (1/(p:ℝ)^2)) := by
  have hh : (8:ℝ)*(2*k+1) < p := by exact_mod_cast h
  have hp : 0 < (p : ℝ) := by linarith
  have hd : 0 < (p : ℝ)-(2*k+1) := by linarith
  unfold reci bias
  refine ⟨by positivity,(div_le_one hd).mpr (by linarith),
    one_div_le_one_div_of_le hd (by linarith),?_,?_⟩
  · field_simp
    linarith
  · have h₁ : 1/((p:ℝ)-(2*k+1)) ≤ 1/p + 2*(2*k+1) * (1/(p:ℝ)^2) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hh.le (by positivity : 0 ≤ 2*(k:ℝ)+1)]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1/(p:ℝ))
      (by positivity : 0 ≤ 2*(2*(k:ℝ)+1) * (1/(p:ℝ)^2))]

theorem bias_window (hw : 8*(2*k+1) ≤ W) (hp : p ∈ window W (2^n)) :
    0 ≤ bias k p ∧ bias k p ≤ 1 ∧ reci p ≤ bias k p ∧ bias k p ≤ 2 * reci p :=
  (bias_bounds (hw.trans_lt (mem_window.mp hp).2.2)).imp_right fun h =>
    ⟨h.1,h.2.1,h.2.2.1⟩

private theorem compare_volume (hw : 8*(2*k+1) ≤ W) (hp : ∀ p ∈ P, W < p) :
    volume (bias k) P ≤ 2 * volume reci P := by
  let b := fun p : ℕ => 2*(2*(k:ℝ)+1) * (1/(p:ℝ)^2)
  have hw' : 8*(2*(k:ℝ)+1) ≤ W := by exact_mod_cast hw
  have hs : ∑ p ∈ P, b p ≤ 1/2 := by
    unfold b
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (tail (by omega : 0 < W) hp) (by positivity : 0 ≤ 2*(2*(k:ℝ)+1))).trans
    have : 0 < (W : ℝ) := by linarith
    field_simp
    linarith
  have hv := volume_two (w := b) (fun _ _ => by unfold b; positivity) hs
  rw [mul_comm 2]
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (zero_le_one.trans
    (volume_one (E := P) (w := reci) (fun p _ => reci_nn p))))
  unfold volume
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · exact fun p h => add_nonneg zero_le_one (bias_bounds (hw.trans_lt (hp p h))).1
  · exact fun p h => (bias_bounds (hw.trans_lt (hp p h))).2.2.2.2

theorem window_split {x y : ℕ} (W : ℕ) (h : x ≤ y) :
    window W y = window W x ∪ window (max W x) y ∧
      Disjoint (window W x) (window (max W x) y) := by
  constructor
  · ext p
    simp only [mem_union,mem_window]
    grind
  · exact disjoint_left.mpr fun _ hp hq =>
      (lt_of_le_of_lt (le_max_right _ _) (mem_window.mp hq).2.2).not_ge (mem_window.mp hp).1

theorem window_decomp {x y : ℕ} (h : x ≤ y) :
    volume reci (Nat.primesLE y) = volume reci (Nat.primesLE x) * volume reci (window x y) := by
  have he : Nat.primesLE y = Nat.primesLE x ∪ window x y := by
    ext p
    simp only [mem_union,mem_window,Nat.mem_primesLE]
    grind
  rw [he]
  exact volume_union reci (disjoint_left.mpr fun _ hp hq =>
    (mem_window.mp hq).2.2.not_ge (Nat.mem_primesLE.mp hp).1)

theorem volume_late (hw : 8*(2*k+1) ≤ W) :
    Tendsto (fun n : ℕ => volume (bias k) (window W (2^n))) atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  obtain ⟨m,hm⟩ := exists_nat_gt (8 * volume reci (Nat.primesLE W) * a)
  filter_upwards [eventually_ge_atTop W,eventually_ge_atTop m] with n hn hmn
  have h := mertens_lower n
  rw [window_decomp (hn.trans Nat.lt_two_pow_self.le),← mul_assoc] at h
  have hp : 0 < 8 * volume reci (Nat.primesLE W) := by
    have := volume_one (E := Nat.primesLE W) (w := reci) fun p _ => reci_nn p
    linarith
  apply le_trans (b := volume reci (window W (2^n)))
  · exact le_of_mul_le_mul_left (hm.le.trans ((Nat.cast_le.mpr hmn).trans h)) hp
  · exact prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (reci_nn p))
      (fun p h => add_le_add le_rfl (bias_window hw h).2.2.1)

theorem volume_ratio (hw : 8*(2*k+1) ≤ W) (hd : 0 < d) (hn : d ≤ n) :
    (d:ℝ) * volume (bias k) (window W (2^n)) ≤
      800*n * volume (bias k) (window W (2^d)) := by
  have hh : (2:ℕ)^d ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  let R := window (max W (2^d)) (2^n)
  have hr : volume (bias k) R ≤ 2 * volume reci (window (2^d) (2^n)) := by
    apply (compare_volume (P := R) hw (fun p hp => (le_max_left _ _).trans_lt
      (mem_window.mp hp).2.2)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      obtain ⟨h₁,h₂,h₃⟩ := mem_window.mp hp
      exact mem_window.mpr ⟨h₁,h₂,(le_max_right _ _).trans_lt h₃⟩
    · exact fun p _ => add_nonneg zero_le_one (reci_nn p)
    · exact fun p _ _ => le_add_of_nonneg_right (reci_nn p)
  have hup := mertens_upper (hd.trans_le hn)
  rw [window_decomp hh] at hup
  have hb : 0 ≤ volume reci (window (2^d) (2^n)) :=
    zero_le_one.trans (volume_one fun p _ => reci_nn p)
  have h : (d:ℝ) * volume (bias k) R ≤ 800 * n := by
    linarith [mul_le_mul_of_nonneg_right (mertens_lower d) hb,
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg d)]
  obtain ⟨he,hd'⟩ := window_split W hh
  rw [he,volume_union _ hd',mul_comm (volume _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (zero_le_one.trans
    (volume_one fun _ hp => (bias_window hw hp).1))

theorem bias_cost (hw : 8*(2*k+1) ≤ W) (n : ℕ) :
    ∑ p ∈ window W (2^n), (bits p : ℝ) * bias k p ≤ 24*n := by
  calc
    _ ≤ ∑ p ∈ window W (2^n), 2 * ((bits p : ℝ) * reci p) := by
      refine sum_le_sum fun p hp => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bias_window hw hp).2.2.2 (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      have h := (sum_le_sum_of_subset_of_nonneg (filter_subset (W < ·) (Nat.primesLE (2^n)))
        (fun i _ _ => mul_nonneg (Nat.cast_nonneg (bits i)) (reci_nn i))).trans (total_cost n)
      unfold window
      linarith

theorem available (hw : 8*(2*k+1) ≤ W) (hd : 0 < d) (hn : d ≤ n) :
    (d:ℝ) * volume (bias k) (window W (2^n)) ≤
      1600*n * ∑ S ∈ (window W (2^n)).powerset.filter (fun S => cost bits S ≤ 48*d),
        weight (bias k) S := by
  have h := cheap_weight (B := 24*d) (by omega) (fun _ hp => (bias_window hw hp).1)
    (by simpa using bias_cost hw d : ∑ p ∈ window W (2^d), (bits p : ℝ)*bias k p ≤ ↑(24*d : ℕ))
  rw [show 2*(24*d) = 48*d by omega] at h
  have hs : window W (2^d) ⊆ window W (2^n) :=
    filter_subset_filter _ (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) hn))
  apply (volume_ratio hw hd hn).trans
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 800*(n:ℝ))).trans
  rw [← mul_assoc,show 800*(n:ℝ)*2 = 1600*n by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (powerset_mono.mpr hs))
    (fun _ hS _ => weight_nn (fun _ h => (bias_window hw h).1)
      (mem_powerset.mp (mem_filter.mp hS).1))

end CoprimeSums.Rough
