module

public import CoprimeSums.Upper.Windows

/-!
# Arbitrary logarithmic savings for a fixed number of shifts

For a given saving k it suffices to have a sufficiently large
fixed number of rows. This estimate is uniform in their actual
positions in the interval, and in the overall translation.
-/

@[expose] public section

open Filter Finset

namespace CoprimeSums

theorem scale_upper {n : ℕ} (hn : 0 < n) : 2^scale n ≤ 16*n := by
  unfold scale
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 (show 8*n ≠ 0 by omega)
  omega

theorem scale_small (k : ℕ) : ∀ᶠ m in atTop, k*scale m ≤ m := by
  filter_upwards [scale_pow 2,scale_tendsto.eventually (eventually_ge_atTop k)] with m hm hk
  rw [sq] at hm
  exact (Nat.mul_le_mul_right _ hk).trans (by omega)

namespace Upper

variable {A B : Finset ℕ} {s m j r L k : ℕ}

private theorem available (hl : L = scale m) (hL : 1024 ≤ L)
    (hm : 2*L^5 ≤ m) (hr : 20*r ≤ L) (hj : j = 2*L*2^(10*r)) :
    2*j*r + 4*L ≤ m := by
  have hp : 1024*L^4 ≤ m := by
    rw [pow_succ] at hm
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hL).trans (by omega)
  have h₁ : 1024*L ≤ m :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 4 ≠ 0) L)).trans hp
  have h₂ : (2^(10*r))^2 ≤ 16*m := by
    rw [← pow_mul,show 10*r*2 = 20*r by ring]
    apply (Nat.pow_le_pow_right (by decide) hr).trans
    rw [hl]
    exact scale_upper (by omega)
  have hh : 4*j*r ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [hj]
    calc
      _ ≤ (4*(2*L*2^(10*r))*L)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = 64*L^4*(2^(10*r))^2 := by ring
      _ ≤ 64*L^4*(16*m) := Nat.mul_le_mul_left _ h₂
      _ = 1024*L^4*m := by ring
      _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hp
  rw [mul_assoc 4] at hh
  rw [mul_assoc 2]
  omega

/-- A sufficient fixed number of shifts. No optimization of this
constant is needed for the asymptotic applications. -/
def width (k : ℕ) := 4*2^(40*(k+1))

theorem fixed_bound (k : ℕ) :
    ∀ᶠ m in atTop, ∀ {s : ℕ} {A B : Finset ℕ}, Free s A B →
      (∀ a ∈ A, a ≤ 2^m) → (∀ b ∈ B, b ≤ 2^m) → width k ≤ A.card →
      B.card * 2^(k*scale m) ≤ 2^m := by
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop 1024),
    scale_pow 5,eventually_ge_atTop (4*(width k)^2)] with m hl hm hwide
  intro s A B h ha hb hA
  obtain ⟨U,hu,hcard⟩ := exists_subset_card_eq hA
  let L := scale m
  let r := L/20
  let n := 2*L
  let j := n*2^(10*r)
  let D := 2^(40*(k+1))
  have hL : 1024 ≤ L := hl
  have hn : 0 < n := by unfold n; omega
  have hnj : n ≤ j := Nat.le_mul_of_pos_right _ (by positivity)
  have hr : 2 ≤ r := by unfold r; omega
  have hspace := available (m := m) (L := L) (r := r) (j := j) rfl hL hm
    (by unfold r; omega) rfl
  have hc : 4*U.card^2*m ≤ 2^n := by
    rw [hcard]
    apply (Nat.mul_le_mul_right _ hwide).trans
    rw [show n = L+L by unfold n; omega,pow_add]
    have h₁ : m ≤ 2^L := by have h₂ : 8*m < 2^L := scale_cut _; omega
    exact Nat.mul_le_mul h₁ h₁
  have hwh : U.card ≤ 2^j := by
    have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) (width k)
    rw [hcard]
    apply (show width k ≤ m by omega).trans
    apply (show m ≤ 2^L by have h₂ : 8*m < 2^L := scale_cut _; omega).trans
    exact Nat.pow_le_pow_right (by decide) (by unfold n at hnj; omega)
  have hD : 4*D ≤ U.card := hcard.ge
  have hg := fixed_gain (fun a h => ha a (hu h)) hn hc hD (le_refl j) s (2^m)
  have hcnt := (h.restrict hu Subset.rfl).bound hb hwh (by omega) hr (D := D)
    (pow_pos (by decide : 0 < 2) _) (by omega) hspace hg
  have hg' : 2^(k*scale m)*2^3 ≤ D^r := by
    unfold D
    rw [← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hmul : k*L ≤ k*(40*r) := Nat.mul_le_mul_left _ (by unfold r; omega)
    change k*L+3 ≤ _
    rw [show 40*(k+1)*r = k*(40*r)+40*r by ring]
    omega
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^3)
  rw [mul_assoc,← pow_add 2 m 3]
  exact (Nat.mul_le_mul_left _ hg').trans hcnt

end Upper
end CoprimeSums
