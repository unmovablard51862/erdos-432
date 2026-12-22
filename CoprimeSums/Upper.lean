module

public import CoprimeSums.Upper.Balance

/-!
# Necessary conditions for large coprime sumsets

These bounds are for the original problem, allowing repeated
representations and zero on either side. The local estimate for each
summand is uniform over every interval of the indicated length.
At every cutoff where the sumset has size at least x / (scale x)^k,
both sides have size √x up to logarithmic factors.
-/

@[expose] public section

open Filter Finset
open scoped Pointwise Classical

namespace CoprimeSums

/-- The points of A in [u,u+x], measured from the left endpoint. -/
noncomputable def part (A : Set ℕ) (u x : ℕ) : Finset ℕ :=
  (Icc 0 x).filter fun n => u+n ∈ A

@[simp] theorem mem_part {A : Set ℕ} {n u x : ℕ} :
    n ∈ part A u x ↔ n ≤ x ∧ u+n ∈ A := by simp [part]

/-- A single summand can include zero. -/
noncomputable def side (A : Set ℕ) (x : ℕ) := (part A 0 x).card

theorem side_eq (A : Set ℕ) (x : ℕ) : side A x = (A ∩ Set.Icc 0 x).ncard := by
  have h : (↑(part A 0 x) : Set ℕ) = A ∩ Set.Icc 0 x := by
    ext n
    simp [and_comm]
  rw [← h,Set.ncard_coe_finset,side]

theorem side_late {A : Set ℕ} (h : A.Infinite) : Tendsto (side A) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  obtain ⟨U,hu,hc⟩ := h.exists_subset_card_eq k
  filter_upwards [eventually_ge_atTop (U.sup id)] with x hx
  rw [← hc]
  apply card_le_card
  intro a ha
  have hle : a ≤ U.sup id := le_sup (f := id) ha
  exact mem_part.mpr ⟨hle.trans hx,by simpa using hu ha⟩

theorem sumset_le_product (A B : Set ℕ) (x : ℕ) :
    sumsetCounting A B x ≤ side A x * side B x := by
  let U := part A 0 x ×ˢ part B 0 x
  let V := U.image fun v => v.1+v.2
  have hs : ((A+B) ∩ Set.Icc 1 x) ⊆ (V : Set ℕ) := by
    rintro _ ⟨⟨a,ha,b,hb,rfl⟩,_,hle⟩
    change a+b ≤ x at hle
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_part.mpr ⟨by omega,by simpa⟩,
      mem_part.mpr ⟨by omega,by simpa⟩⟩,rfl⟩
  apply (Set.ncard_le_ncard hs V.finite_toSet).trans
  rw [Set.ncard_coe_finset]
  exact (card_image_le (s := U)).trans_eq (card_product _ _)

variable {A B : Set ℕ}

theorem free_part (h : (A+B).Pairwise Nat.Coprime) (u v x : ℕ) :
    Upper.Free (u+v) (part A u x) (part B v x) := by
  have hs (a) (ha : a ∈ part A u x) (b) (hb : b ∈ part B v x) :
      u+v+a+b ∈ A+B := by
    rw [show u+v+a+b = (u+a)+(v+b) by omega]
    exact Set.add_mem_add (mem_part.mp ha).2 (mem_part.mp hb).2
  exact fun a ha b hb c hc d hd => h (hs a ha b hb) (hs c hc d hd)

/-- An infinite set of rows forces an arbitrary logarithmic saving
for the number of columns, uniformly in the location of the interval. -/
theorem sparse_side (ha : A.Infinite) (h : (A+B).Pairwise Nat.Coprime) (k : ℕ) :
    ∀ᶠ x in atTop, ∀ u : ℕ, (part B u x).card * scale x^k ≤ x := by
  filter_upwards [Upper.fixed_interval k,
    (side_late ha).eventually (eventually_ge_atTop (Upper.width (k+4)))] with x hx hw
  exact fun u => hx (free_part h 0 u x) (fun _ he => (mem_part.mp he).1)
    (fun _ he => (mem_part.mp he).1) hw

/-- If A grows at most polylogarithmically, a density of x/(log x)^k
cannot occur even along a subsequence. -/
theorem sparse_sumset (ha : A.Infinite) (h : (A+B).Pairwise Nat.Coprime)
    {d : ℕ} (hu : ∀ᶠ x in atTop, side A x ≤ scale x^d) (k : ℕ) :
    ∀ᶠ x in atTop, sumsetCounting A B x * scale x^k ≤ x := by
  filter_upwards [hu,sparse_side ha h (d+k)] with x hx hb
  apply (Nat.mul_le_mul_right _ (sumset_le_product A B x)).trans
  rw [mul_comm (side A x),mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)).trans (by
    rw [← pow_add]
    exact hb 0)

/-- An interval version. A large product of the two local counts
already forces balance. -/
theorem balance_local (ha : A.Infinite) (h : (A+B).Pairwise Nat.Coprime) (k : ℕ) :
    ∀ᶠ x in atTop, ∀ u : ℕ, x ≤ side A x * (part B u x).card * scale x^k →
      (part B u x).card^2 ≤ x*scale x^29 := by
  filter_upwards [Upper.balance_interval k,
    (side_late ha).eventually (eventually_ge_atTop (Upper.width (16+(k+4))))] with x hx hw
  exact fun u => hx (free_part h 0 u x) (fun _ he => (mem_part.mp he).1)
    (fun _ he => (mem_part.mp he).1) hw

private theorem lower_square {x a b k : ℕ} (hx : 0 < x) (hc : x ≤ a*b*scale x^k)
    (hb : b^2 ≤ x*scale x^29) : x ≤ a^2 * scale x^(2*k+29) := by
  apply Nat.le_of_mul_le_mul_right _ hx
  calc
    x*x ≤ (a*b*scale x^k)^2 := by rw [← sq]; exact Nat.pow_le_pow_left hc 2
    _ = a^2 * b^2 * scale x^(2*k) := by rw [mul_pow,mul_pow,← pow_mul,mul_comm k]
    _ ≤ a^2 * (x*scale x^29) * scale x^(2*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = _ := by rw [pow_add]; ring

/-- A necessary condition on both summands at every near-linear
cutoff. The exponent 29 on the upper side does not depend on k. -/
theorem balance_at_peaks (ha : A.Infinite) (hb : B.Infinite)
    (h : (A+B).Pairwise Nat.Coprime) (k : ℕ) :
    ∀ᶠ x in atTop, x ≤ sumsetCounting A B x * scale x^k →
      (side A x^2 ≤ x*scale x^29 ∧ x ≤ side A x^2 * scale x^(2*k+29)) ∧
      (side B x^2 ≤ x*scale x^29 ∧ x ≤ side B x^2 * scale x^(2*k+29)) := by
  have h' : (B+A).Pairwise Nat.Coprime := by rwa [add_comm]
  filter_upwards [balance_local ha h k,balance_local hb h' k,eventually_ge_atTop 1]
    with x hab hba hx
  intro hs
  have hp := hs.trans (Nat.mul_le_mul_right _ (sumset_le_product A B x))
  have hp' := hp
  rw [mul_comm (side A x)] at hp'
  have hu := hab 0 hp
  have hv := hba 0 hp'
  exact ⟨⟨hv,lower_square hx hp hu⟩,⟨hu,lower_square hx hp' hv⟩⟩

end CoprimeSums
