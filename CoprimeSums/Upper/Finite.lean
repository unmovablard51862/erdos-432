module

public import CoprimeSums.Upper.Load

/-!
# Two estimates for rectangles in intervals of length 2^m

When one side has at least a fixed power of m elements, the other
has a power saving. At a fixed positive power of 2^m on the first
side, the second side is at most a square root times a power of m.
-/

@[expose] public section

open Finset CoprimeSums.Brun

namespace CoprimeSums.Upper

variable {A B : Finset ℕ} {s m j r : ℕ}

private theorem budget (hj : 4*scale m ≤ j) (hr : 2 ≤ r) (hm : 2*j*r + 4*scale m ≤ m) :
    (2*j)^2 * (m+1) * (r*(2*2^(j-4*scale m))) < 2^j := by
  have hpos : 0 < j := by have := scale_pos m; omega
  have hj' : 2*j ≤ m := (Nat.le_mul_of_pos_right _ (by omega : 0 < r)).trans
    (by omega)
  have hr' : r ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*j)).trans
    (by omega)
  have hm' : 0 < m := by omega
  have hle : (2*j)^2 * (m+1) * (r*2) < 2^(4*scale m) := by
    rw [mul_comm 4, pow_mul]
    calc
      _ ≤ (8*m)^2 * (8*m) * (8*m) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)) (by omega)
      _ = (8*m)^4 := by ring
      _ < _ := Nat.pow_lt_pow_left (scale_cut m) (by decide)
  rw [← mul_assoc r,← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right hle (by positivity : 0 < 2^(j-4*scale m))).trans_eq
    (by rw [← pow_add,Nat.add_sub_of_le hj])

/-- No assumption of uniqueness of representations is needed. -/
theorem Free.finite_bound (h : Free s A B) (ha : ∀ a ∈ A, a ≤ 2^m)
    (hb : ∀ b ∈ B, b ≤ 2^m) (hc : 2^j ≤ A.card)
    (hj : 4*scale m ≤ j) (hr : 2 ≤ r) (hm : 2*j*r + 4*scale m ≤ m) :
    B.card * 2^((j-4*scale m)*r) ≤ 2^(m+3) := by
  obtain ⟨U,hU,hcard⟩ := exists_subset_card_eq hc
  have hj' : 3 ≤ j := by have := scale_pos m; omega
  rw [pow_mul]
  apply (h.restrict hU Subset.rfl).bound (D := 2^(j-4*scale m)) (r := r) hb hcard.le (by omega) hr
    (pow_pos (by decide : 0 < 2) _) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)) hm
  apply gain_of_load Subset.rfl (fun _ hp => valid_blocked _ _ _ (Nat.prime_of_mem_primesLE hp))
    (by positivity)
  have ht := load_bound (fun a h => ha a (hU h)) hcard hj' s (2^m)
  have hj'' : 0 < j := by omega
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ (2*(j:ℝ))^2 * (m+1))
  apply lt_of_lt_of_le _ ht
  exact_mod_cast budget hj hr hm

theorem Free.first_bound (h : Free s A B) (ha : ∀ a ∈ A, a ≤ 2^m)
    (hb : ∀ b ∈ B, b ≤ 2^m) (hm : 200*scale m ≤ m)
    (hc : 2^(16*scale m) ≤ A.card) : B.card * 2^(m/4) ≤ 2^(m+3) := by
  let L := scale m
  let r := (m-4*L)/(32*L)
  have hL : 0 < L := scale_pos m
  have he : 32*L*r ≤ m-4*L := Nat.mul_div_le _ _
  have hlt : m-4*L < 32*L*(r+1) := Nat.lt_mul_div_succ _ (by omega)
  have he' : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < 32*L)).mpr (by
    unfold L
    omega)
  have ht : 2*(16*L)*r + 4*L ≤ m := by
    rw [show 2*(16*L)=32*L by ring]
    change 200*L ≤ m at hm
    omega
  apply le_trans _ (h.finite_bound ha hb hc (by omega) he' ht)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  change m/4 ≤ (16*L-4*L)*r
  rw [show 16*L-4*L = 12*L by omega,mul_assoc]
  rw [mul_add,mul_one,mul_assoc] at hlt
  change 200*L ≤ m at hm
  omega

theorem Free.square_bound (h : Free s A B) (ha : ∀ a ∈ A, a ≤ 2^m)
    (hb : ∀ b ∈ B, b ≤ 2^m) (hm : 200*scale m ≤ m)
    (hc : 2^(m/5) ≤ A.card) : B.card^2 ≤ 2^(m+28*scale m+12) := by
  let j := (m-4*scale m)/6
  have hj : 4*scale m ≤ j := by unfold j; omega
  have hj' : 2*j*3 + 4*scale m ≤ m := by unfold j; omega
  have hle : j ≤ m/5 := by unfold j; omega
  have hh := h.finite_bound ha hb ((Nat.pow_le_pow_right (by decide) hle).trans hc)
    hj (by decide : 2 ≤ 3) hj'
  let z := (j-4*scale m)*3
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2^z)^2)
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left hh 2).trans
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold z j
  omega

end CoprimeSums.Upper
