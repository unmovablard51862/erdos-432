module

public import CoprimeSums.Upper.Fixed

/-!
# Balance at cutoffs of large product

Suppose the product of the side counts is at least the interval length
divided by a fixed power of its binary length. The fixed-width
bound first forces growth beyond any prescribed power of that binary
length. A second estimate forces growth by a positive power of the
length itself. The final estimate reaches the square-root scale.
-/

@[expose] public section

open Filter Finset

namespace CoprimeSums.Upper

variable {A B : Finset ℕ} {s m k a b u d v : ℕ}

private theorem recover (h : 2^m ≤ a*b*2^u) (hb : b*2^d ≤ 2^(m+v))
    {l : ℕ} (hd : l+u+v ≤ d) : 2^l ≤ a := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(m+u+v))
  calc
    _ = 2^m * 2^(l+u+v) := by rw [← pow_add,← pow_add]; congr 1; omega
    _ ≤ a*b*2^u * 2^d := Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) hd)
    _ = a * (b*2^d) * 2^u := by ring
    _ ≤ a * 2^(m+v) * 2^u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = _ := by rw [mul_assoc,← pow_add,add_right_comm m v u]

theorem balance (k : ℕ) :
    ∀ᶠ m in atTop, ∀ {s : ℕ} {A B : Finset ℕ}, Free s A B →
      (∀ a ∈ A, a ≤ 2^m) → (∀ b ∈ B, b ≤ 2^m) →
      width (16+k) ≤ A.card → 2^m ≤ A.card*B.card*2^(k*scale m) →
      B.card^2 ≤ 2^(m+28*scale m+12) := by
  filter_upwards [fixed_bound (16+k),scale_small (200+40*k),eventually_ge_atTop 200]
    with m hsmall hm hm'
  intro s A B h ha hb hwide hprod
  rw [add_mul,mul_assoc] at hm
  have h₁ : 2^(16*scale m) ≤ A.card :=
    recover (v := 0) hprod (hsmall h ha hb hwide) (by rw [add_mul,Nat.add_zero])
  have h₂ := h.first_bound ha hb (by omega) h₁
  have h₃ : 2^(m/5) ≤ A.card := recover hprod h₂ (by omega)
  exact h.square_bound ha hb (by omega) h₃

private theorem scale_factor (m k : ℕ) : m^k*16 ≤ 2^((k+4)*scale m) := by
  have h₁ : m ≤ 2^scale m := by have := scale_cut m; omega
  have h₂ : 2 ≤ 2^scale m := Nat.pow_le_pow_right (by decide : 0 < 2) (scale_pos _)
  rw [mul_comm (k+4),pow_mul,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h₁ k) (Nat.pow_le_pow_left h₂ 4)

theorem balance_interval (k : ℕ) :
    ∀ᶠ x in atTop, ∀ {s : ℕ} {A B : Finset ℕ}, Free s A B →
      (∀ a ∈ A, a ≤ x) → (∀ b ∈ B, b ≤ x) →
      width (16+(k+4)) ≤ A.card → x ≤ A.card*B.card*scale x^k →
      B.card^2 ≤ x*scale x^29 := by
  filter_upwards [scale_tendsto.eventually (balance (k+4)),eventually_ge_atTop 1,
    scale_tendsto.eventually (eventually_ge_atTop (2^16*16^28))] with x hx hx' hlog
  intro s A B h ha hb hw hp
  let m := scale x
  have hpos : 0 < m := scale_pos _
  have hl : x ≤ 2^m := le_trans (by omega) (scale_cut x).le
  have hu : 2^m ≤ 16*x := scale_upper hx'
  have hm : 2^m ≤ A.card * B.card * 2^((k+4)*scale m) := by
    apply hu.trans
    apply (Nat.mul_le_mul_left _ hp).trans
    rw [show 16*(A.card*B.card*scale x^k) = A.card*B.card*(m^k*16) by unfold m; ring]
    exact Nat.mul_le_mul_left _ (scale_factor _ _)
  apply (hx h (fun a he => (ha _ he).trans hl) (fun b he => (hb _ he).trans hl) hw hm).trans
  change 2^(m+28*scale m+12) ≤ x*m^29
  calc
    _ = 2^m * (2^scale m)^28 * 2^12 := by
      rw [pow_add,pow_add 2 m,mul_comm 28,pow_mul]
    _ ≤ 16*x * (16*m)^28 * 2^12 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hu (Nat.pow_le_pow_left (scale_upper hpos) _))
    _ = x * (m^28 * (2^16*16^28)) := by ring
    _ ≤ _ := by rw [pow_succ m 28]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog)

theorem fixed_interval (k : ℕ) :
    ∀ᶠ x in atTop, ∀ {s : ℕ} {A B : Finset ℕ}, Free s A B →
      (∀ a ∈ A, a ≤ x) → (∀ b ∈ B, b ≤ x) →
      width (k+4) ≤ A.card → B.card * scale x^k ≤ x := by
  filter_upwards [scale_tendsto.eventually (fixed_bound (k+4)),eventually_ge_atTop 1] with x hx hx'
  intro s A B h ha hb hw
  have hl : x ≤ 2^scale x := le_trans (by omega) (scale_cut x).le
  have he := hx h (fun a he => (ha _ he).trans hl) (fun b he => (hb _ he).trans hl) hw
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 16)
  rw [mul_comm x]
  apply le_trans _ (he.trans (scale_upper hx'))
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (scale_factor _ _)

end CoprimeSums.Upper
