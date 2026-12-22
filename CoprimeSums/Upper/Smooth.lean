module

public import CoprimeSums.Brun.Progression

/-!
# Smoothing by short translations

Each round of averaging halves the error for a residue class of
modulus at most H/2. If kH ≤ X, summing the resulting nonnegative
weights over [0,2X] still covers the original weights on [X,2X].
-/

@[expose] public section

open Finset

namespace CoprimeSums.Upper

noncomputable def smooth (H : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, x => f x
  | k+1, f, x => (∑ t ∈ range H, smooth H k f (x+t)) / H

variable {H k q X : ℕ} {f g : ℕ → ℝ}

theorem smooth_add (H k : ℕ) (f g : ℕ → ℝ) (x : ℕ) :
    smooth H k (fun n => f n + g n) x = smooth H k f x + smooth H k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [smooth,ih,sum_add_distrib,add_div]

theorem smooth_mul (H k : ℕ) (f : ℕ → ℝ) (c : ℝ) (x : ℕ) :
    smooth H k (fun n => c * f n) x = c * smooth H k f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [smooth,ih,← mul_sum,mul_div_assoc]

theorem smooth_const (h : 0 < H) (k : ℕ) (c : ℝ) (x : ℕ) :
    smooth H k (fun _ => c) x = c := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [smooth,ih,sum_const,nsmul_eq_mul,card_range]
    exact mul_div_cancel_left₀ _ (by positivity)

theorem smooth_nn (hf : ∀ n, 0 ≤ f n) (H k x : ℕ) : 0 ≤ smooth H k f x := by
  induction k generalizing x with
  | zero => exact hf _
  | succ k ih =>
    rw [smooth]
    exact div_nonneg (sum_nonneg (fun _ _ => ih _)) (by positivity)

private theorem sum_div (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv,sum_mul]

private theorem zero_period (h : ∀ x, ∑ t ∈ range q, f (x+t) = 0) (H k x : ℕ) :
    ∑ t ∈ range q, smooth H k f (x+t) = 0 := by
  induction k generalizing x with
  | zero => exact h _
  | succ k ih =>
    simp only [smooth,← sum_div]
    rw [sum_comm]
    have he (u : ℕ) : ∑ t ∈ range q, smooth H k f (x+t+u) = 0 := by
      simp_rw [add_right_comm x _ u]
      exact ih _
    simp only [he,sum_const_zero,zero_div]

private theorem zero_multiple (h : ∀ x, ∑ t ∈ range q, f (x+t) = 0) (x m : ℕ) :
    ∑ t ∈ range (q*m), f (x+t) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [← add_assoc,h,add_zero]

private theorem decay (hq : 0 < q) (hH : 2*q ≤ H)
    (h : ∀ x, ∑ t ∈ range q, f (x+t) = 0) (hb : ∀ x, |f x| ≤ 1) (k x : ℕ) :
    |smooth H k f x| ≤ 1 / 2^k := by
  have hp : 0 < H := by omega
  induction k generalizing x with
  | zero => simpa only [smooth,pow_zero,div_one] using hb x
  | succ k ih =>
    rw [smooth,abs_div,abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)),div_le_iff₀ (by positivity)]
    conv_lhs => arg 1; arg 1; rw [← Nat.div_add_mod H q]
    rw [sum_range_add,zero_multiple (zero_period h H k) _ _,zero_add]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _t ∈ range (H%q), (1:ℝ) / 2^k := sum_le_sum (fun _ _ => ih _)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_range,pow_succ]
        have hc : 2*(↑(H%q):ℝ) ≤ H := by exact_mod_cast
          (show 2*(H%q) ≤ H by have := Nat.mod_lt H hq; omega)
        field_simp
        linarith

def indicator (q a n : ℕ) : ℝ := if n ≡ a [MOD q] then 1 else 0

theorem residue_smooth (hq : 0 < q) (hH : 2*q ≤ H) (a k x : ℕ) :
    |smooth H k (indicator q a) x - 1/(q:ℝ)| ≤ 1/2^k := by
  have hp : 0 < H := by omega
  let f := fun n => indicator q a n + -(1/(q:ℝ))
  have h (y : ℕ) : ∑ t ∈ range q, f (y+t) = 0 := by
    have he : ∑ t ∈ range q, indicator q a (y+t) = 1 := by
      have he' : ∑ t ∈ Ico y (y+q), indicator q a t = 1 := by
        simp only [indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast Brun.slice_period hq y a
      rwa [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at he'
    simp only [f,sum_add_distrib,he,sum_const,nsmul_eq_mul,card_range,mul_neg]
    rw [mul_one_div_cancel (by positivity : (q:ℝ) ≠ 0),add_neg_cancel]
  have hb (y : ℕ) : |f y| ≤ 1 := by
    have hh : 1/(q:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hq)
    have hl : 0 ≤ 1/(q:ℝ) := by positivity
    unfold f indicator
    split <;> rw [abs_le] <;> constructor <;> linarith
  simpa only [f,smooth_add,smooth_const hp,sub_eq_add_neg] using decay hq hH h hb k x

theorem cover {S : Finset ℕ} (hS : ∀ b ∈ S, b ≤ X) (hf : ∀ n, 0 ≤ f n)
    (hH : 0 < H) (hk : k*H ≤ X) :
    ∑ b ∈ S, f (b+X) ≤ ∑ n ∈ range (2*X+1), smooth H k f n := by
  suffices ∀ u : ℕ, u+k*H ≤ X →
      ∑ b ∈ S, f (b+X) ≤ ∑ n ∈ range (2*X+1), smooth H k f (n+u) by
    simpa using this 0 (by simpa)
  clear hk
  induction k with
  | zero =>
    intro u hu
    refine sum_le_sum_of_injOn (fun b => b+X-u) ?_ ?_ ?_ (fun _ _ _ => hf _)
    · intro a _ b _ he
      dsimp at he
      omega
    · intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (by have := hS _ hb; omega)
    · intro b _
      rw [smooth,Nat.sub_add_cancel (by omega)]
  | succ k ih =>
    intro u hu
    rw [Nat.succ_mul] at hu
    simp only [smooth,← sum_div]
    rw [le_div_iff₀ (by positivity),sum_comm,mul_comm]
    apply le_trans _ (sum_le_sum (s := range H) (f := fun _ => ∑ b ∈ S, f (b+X))
      (g := fun t => ∑ n ∈ range (2*X+1), smooth H k f (n+u+t)) (by
        intro t ht
        simp only [add_assoc]
        exact ih (u+t) (by have := mem_range.mp ht; omega)))
    simp

end CoprimeSums.Upper
