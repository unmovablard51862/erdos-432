module

public import CoprimeSums.Rough.Cost

/-!
# A single shift in a group of size J

The bound for the expected cost is 384 n / (J m). Summing over the
group cancels J, leaving the saving of a factor m.
-/

@[expose] public section

open Filter Finset

namespace CoprimeSums.Rough

private theorem normalize {V I H C J m n R : ℝ}
    (hp : 0 < m) (hj : 0 < J) (hn : 0 ≤ n) (hr : R = J*m^2)
    (hv : 6400*R ≤ V) (h₁ : V ≤ 6400*R*I) (h₂ : 6400*R*I ≤ 16*V)
    (h₃ : m*V ≤ 6400*R*H) (h₄ : 6400*R*H ≤ 2*m*V)
    (hc : 6400*R*R*C ≤ 384*n*m*V) :
    1 ≤ I ∧ V*I ≤ 102400*J*H^2 ∧ J*H^2 ≤ V*I ∧ J*m*C ≤ 384*n*I := by
  have hr' : 0 < R := by rw [hr]; positivity
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hv
  have hp' := (mul_pos hp hV).le.trans h₃
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 6400*R)
    simpa only [mul_one] using hv.trans h₁
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (6400*R)^2)
    calc
      _ = 6400*R*V*(6400*R*I) := by ring
      _ ≤ 6400*R*V*(16*V) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = 102400*J*(m*V)^2 := by rw [hr]; ring
      _ ≤ 102400*J*(6400*R*H)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity)
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (6400*R)^2)
    calc
      _ = J * (6400*R*H)^2 := by ring
      _ ≤ J * (2*m*V)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp' h₄ _) hj.le
      _ = 4*R*V^2 := by rw [hr]; ring
      _ ≤ 6400*R*V^2 := by nlinarith [mul_nonneg hr'.le (sq_nonneg V)]
      _ = 6400*R*V*V := by ring
      _ ≤ 6400*R*V*(6400*R*I) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 6400*R*m)
    calc
      _ = 6400*R*R*C := by rw [hr]; ring
      _ ≤ _ := hc
      _ ≤ 384*n*m*(6400*R*I) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by ring

private theorem from_bands {w : ℕ → ℝ} {P : Finset ℕ} {n J m R : ℕ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (hm : 0 < m) (hj : 2^m ≤ J)
    (hr : R = J*m^2) (hv : (6400:ℝ)*R ≤ volume w P)
    (hB : ∀ i, 2^i ≤ R → Nonempty (Band w P n R i)) :
    Nonempty (Trial w bits P n J m) := by
  classical
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hj
  have hR : 2^m ≤ R := by rw [hr]; exact hj.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hall (i : ℕ) (hi : i < m) := (hB i ((Nat.pow_le_pow_right (by decide) hi.le).trans hR)).some
  let B : Bands.Data w P n R m := {
    family := fun i => if h : i < m then (hall i h).sets else ∅
    sub := fun i hi => by rw [dite_eq_left hi]; exact (hall i hi).sub
    cap := fun i hi => by rw [dite_eq_left hi]; exact (hall i hi).cap
    low := fun i hi => by rw [dite_eq_left hi]; exact (hall i hi).lower
    high := fun i hi => by rw [dite_eq_left hi]; exact (hall i hi).upper
  }
  have h := normalize (m := m) (J := J) (R := R) (n := n)
    (by exact_mod_cast hm) (by exact_mod_cast hj') (by positivity) (by exact_mod_cast hr)
    hv (B.floor hm hw) (B.ceiling hw) B.linear_bounds.1 B.linear_bounds.2 (B.total hw)
  exact ⟨B.funOf,fun S _ => B.nn S,fun S _ => B.top S,fun _ _ => B.support hR,
    h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem trial_late {k W m J : ℕ} (hw : 8*(2*k+1) ≤ W) (hm : 0 < m) (hj : 2^m ≤ J) :
    ∀ᶠ n in atTop, Nonempty (Trial (bias k) bits (window W (2^n)) n J m) := by
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hj
  let R := J*m^2
  have hr : 0 < R := by unfold R; positivity
  filter_upwards [bands_late hw hr,(volume_late hw).eventually
    (eventually_ge_atTop (6400*(R:ℝ)))] with n hb hv
  exact from_bands (fun _ h => (bias_window hw h).1) hm hj rfl hv hb

end CoprimeSums.Rough
